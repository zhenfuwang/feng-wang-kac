import FengWangKac.KacFisherPropagationOrbit
import FengWangKac.KacProbability

/-!
# Compactness between stationary Gaussian barriers

We use W as a positive comparison density and R as the center. The
initial density lies strictly inside the interval from R-W to R+W.
The room on either side absorbs the replacement error on each compact
set. Clipping outside this interval ensures a global dual norm bound.
-/

noncomputable section
open MeasureTheory Real Filter Set
open scoped ContDiff Topology

namespace FengWangKac.KacFisherPropagation

variable {N : ℕ} {F G : Configuration N → ℝ} {W R : RadialWeight N}
  {P : Level → ℕ → Configuration N → ℝ}

structure Window (F : Configuration N → ℝ) (W R : RadialWeight N) : Prop where
  gap : ∀ V, W.density V < R.density V
  lower : ∀ V, 2 * (R.density V - W.density V) ≤ F V
  upper : ∀ V, F V ≤ W.density V
  gaussian : ∃ C > (0:ℝ), ∃ c > (0:ℝ), ∃ D > (0:ℝ), ∃ d > (0:ℝ), ∀ V,
    d * exp (-D * energy V) ≤ R.density V - W.density V ∧
    R.density V + W.density V ≤ C * exp (-c * energy V)

theorem window_exists (N : ℕ) {a : InitialBounds} {f : Velocity → ℝ}
    (hf : InitialDensity a f) : ∃ W R : RadialWeight N, Window (tensorDensity f) W R := by
  obtain ⟨C,hC,c,hc,D,hD,d,hd,_,hb,hi,hj⟩ := hf.integrable_radial_sandwich N
  let W : RadialWeight N := ⟨fun x => C * exp (-c*x),by fun_prop,
    fun x _ => mul_pos hC (exp_pos _),hj⟩
  let R : RadialWeight N := ⟨fun x => C * exp (-c*x) + d * exp (-D*x) / 2,by fun_prop,
    fun x _ => add_pos (mul_pos hC (exp_pos _)) (half_pos (mul_pos hd (exp_pos _))),
    hj.add (hi.div_const _)⟩
  have he (V) : R.density V = W.density V + d * exp (-D * energy V) / 2 := rfl
  refine ⟨W,R,fun V => ?_,fun V => ?_,fun V => (hb V).2,
    3*C,by positivity,c,hc,D,hD,d/2,half_pos hd,fun V => ?_⟩
  · rw [he]
    exact lt_add_of_pos_right _ (by positivity)
  · rw [he,add_sub_cancel_left,mul_div_cancel₀ _ (by norm_num)]
    exact (hb V).1
  · rw [he,add_sub_cancel_left]
    change _ ∧ C * exp (-c * energy V) + _ + C * exp (-c * energy V) ≤ _
    constructor
    · exact le_of_eq (by ring)
    · linarith only [(hb V).1,(hb V).2,mul_pos hC (exp_pos (-c * energy V))]

def clipped (W R : RadialWeight N) (G : Configuration N → ℝ) (V : Configuration N) :=
  max (-1:ℝ) (min 1 ((G V - R.density V) / W.density V))

theorem clipped_continuous (W R : RadialWeight N) (hg : Continuous G) :
    Continuous (clipped W R G) :=
  continuous_const.max (continuous_const.min
    ((hg.sub (R.smooth.comp contDiff_energy).continuous).div
      (W.smooth.comp contDiff_energy).continuous (fun V => (W.pos V).ne')))

theorem clipped_bound (W R : RadialWeight N) (G : Configuration N → ℝ) (V : Configuration N) :
    |clipped W R G V| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem clipped_eq {V : Configuration N}
    (h : R.density V - W.density V ≤ G V ∧ G V ≤ R.density V + W.density V) :
    R.density V + clipped W R G V * W.density V = G V := by
  have hlo : -1 ≤ (G V - R.density V) / W.density V :=
    (le_div_iff₀ (W.pos _)).mpr (by linarith only [h.1])
  have hup : (G V - R.density V) / W.density V ≤ 1 :=
    (div_le_iff₀ (W.pos _)).mpr (by linarith only [h.2])
  rw [clipped,min_eq_right hup,max_eq_right hlo,div_mul_cancel₀ _ (W.pos V).ne']
  ring

theorem Window.initial (w : Window F W R) (V : Configuration N) :
    R.density V + clipped W R F V * W.density V = F V := by
  apply clipped_eq
  constructor <;> linarith only [w.gap V,w.lower V,w.upper V,R.pos V]

theorem Window.on_compact [NeZero N] (w : Window F W R) (p : Orbit F P)
    {D : Set (Configuration N)} (hd : IsCompact D) (T : ℝ) :
    ∀ᶠ j in stages, ∀ k : ℕ, (k:ℝ) * stepSize j ≤ T → ∀ V ∈ D,
      R.density V + clipped W R (P j k) V * W.density V = P j k V := by
  have hgap : Continuous (fun V => R.density V - W.density V) :=
    (R.smooth.comp contDiff_energy).continuous.sub (W.smooth.comp contDiff_energy).continuous
  by_cases hn : D.Nonempty
  case neg => exact Eventually.of_forall fun _ _ _ V hV => (hn ⟨V,hV⟩).elim
  obtain ⟨V₀,_,hm⟩ := hd.exists_isMinOn hn hgap.continuousOn
  let δ := R.density V₀ - W.density V₀
  have hδ : 0 < δ := sub_pos.mpr (w.gap _)
  have hb (V) (hV : V ∈ D) : δ ≤ R.density V - W.density V := hm hV
  have he := size_limit.const_mul (T+1)
  rw [mul_zero] at he
  have hD : ∀ᶠ j : Level in stages, D ⊆ lowEnergy j.1 N :=
    all_stages ((exhaust hd).mono fun _ hr => Eventually.of_forall fun _ =>
      Eventually.of_forall fun _ => hr)
  filter_upwards [hD,he.eventually (gt_mem_nhds hδ)] with j hj ht k hk V hV
  have hball (U) (hU : energy U = energy V) : U ∈ lowEnergy j.1 N :=
    show energy U ≤ j.1 * (N:ℝ) by rw [hU]; exact hj hV
  have ha (U) (hU : energy U = energy V) :
      2 * (R.density V - W.density V) ≤ F U ∧ F U ≤ W.density V := by
    have h₁ : R.density V = R.density U := congrArg R.w hU.symm
    have h₂ : W.density V = W.density U := congrArg W.w hU.symm
    rw [h₁,h₂]
    exact ⟨w.lower U,w.upper U⟩
  obtain ⟨hl,hu⟩ := (p j.1).envelope j.2.1 j.2.2 k hk hball ha V rfl
  apply clipped_eq
  have hδ' := ht.le.trans (hb V hV)
  change (T+1) * scale j.2.2 ≤ R.density V - W.density V at hδ'
  constructor <;> linarith only [hl,hu,hδ',W.pos V]

end FengWangKac.KacFisherPropagation
