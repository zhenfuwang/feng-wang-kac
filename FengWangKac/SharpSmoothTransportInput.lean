import FengWangKac.KacProbability
import FengWangKac.KacPerturbationWeight

/-!
# Initial data dominated by an integrable radial density

Positive combinations and ordered differences stay in this class.
After normalization such data generate a weak Kac solution between
zero and a fixed radial multiple, by the radial construction used
for the original article.
-/

noncomputable section
open Real MeasureTheory Set

namespace FengWangKac.Sharp

variable {N : ℕ} {F G : Configuration N → ℝ}

structure RadialInput (F : Configuration N → ℝ) : Prop where
  integrable : Integrable F
  nonneg : ∀ᵐ V ∂volume, 0 ≤ F V
  upper : ∃ W : RadialWeight N, F ≤ᵐ[volume] W.density

theorem RadialInput.scale (h : RadialInput F) {a : ℝ} (ha : 0 ≤ a) :
    RadialInput (fun V => a * F V) := by
  obtain ⟨W,hw⟩ := h.upper
  let U : RadialWeight N := ⟨fun x => (1+a)*W.w x,contDiff_const.mul W.smooth,
    fun x hx => mul_pos (by positivity) (W.positive x hx), W.integrable.const_mul _⟩
  refine ⟨h.integrable.const_mul _, h.nonneg.mono fun _ hv => mul_nonneg ha hv, U,?_⟩
  filter_upwards [hw,h.nonneg] with V hv hx
  exact mul_le_mul (le_add_of_nonneg_left zero_le_one) hv hx (by positivity)

theorem RadialInput.add (h : RadialInput F) (k : RadialInput G) :
    RadialInput (fun V => F V + G V) := by
  obtain ⟨W,hw⟩ := h.upper
  obtain ⟨U,hu⟩ := k.upper
  let R : RadialWeight N := ⟨fun x => W.w x + U.w x,W.smooth.add U.smooth,
    fun x hx => add_pos (W.positive x hx) (U.positive x hx),W.integrable.add U.integrable⟩
  refine ⟨h.integrable.add k.integrable,?_,R,?_⟩
  · filter_upwards [h.nonneg,k.nonneg] with V hv hu
    exact add_nonneg hv hu
  filter_upwards [hw,hu] with V hv hv'
  exact add_le_add hv hv'

theorem RadialInput.sub (h : RadialInput F) (k : RadialInput G) (hle : G ≤ᵐ[volume] F) :
    RadialInput (fun V => F V - G V) := by
  obtain ⟨W,hw⟩ := h.upper
  refine ⟨h.integrable.sub k.integrable,hle.mono fun _ hv => sub_nonneg.mpr hv,W,?_⟩
  filter_upwards [hw,k.nonneg] with V hv hv'
  exact (sub_le_self _ hv').trans hv

theorem RadialInput.realize (h : RadialInput F) {a : ℝ} (ha : 0 < a)
    (hm : (∫ V, F V) = a) :
    ∃ P : ℝ → Configuration N → ℝ, IsWeakKacSolution P ∧ EnergyLocallyBounded P ∧
      F = fun V => a * P 0 V := by
  obtain ⟨W,hw⟩ := h.upper
  let U : RadialWeight N := ⟨fun x => W.w x / a,W.smooth.div_const _,
    fun x hx => div_pos (W.positive x hx) ha,W.integrable.div_const _⟩
  let u := fun V => F V / W.density V - 1
  have hu : AEStronglyMeasurable u U.law :=
    ((h.integrable.aemeasurable.div W.integrable.aemeasurable).sub
      aemeasurable_const).aestronglyMeasurable.mono_ac U.law_ac
  have hb : ∀ᵐ V ∂U.law, |u V| ≤ 1 := by
    apply U.ae_iff.mpr
    filter_upwards [hw,h.nonneg] with V hv hv'
    have he := (div_le_one (W.pos V)).mpr hv
    have he' := div_nonneg hv' (W.pos V).le
    unfold u
    rw [abs_le]
    constructor <;> linarith only [he,he']
  have he : (fun V => U.density V + u V * U.density V) = fun V => F V / a := by
    funext V
    change W.density V / a + (F V / W.density V - 1) * (W.density V / a) = _
    have := W.pos V
    field_simp
    ring
  obtain ⟨P,hP,h₀,hb'⟩ := U.probability_solution U hu hb (fun _ => le_rfl)
    (by rw [he,integral_div,hm,div_self ha.ne'])
  refine ⟨P,hP,?_,?_⟩
  · intro R
    obtain ⟨K,hK⟩ := (isCompact_Icc (a := (0:ℝ)) (b := R)).exists_bound_of_continuousOn
      U.smooth.continuous.continuousOn
    refine ⟨1+2*|K|,by positivity,fun t _ => ?_⟩
    filter_upwards [hb' t] with V hv he'
    have hw' : U.density V ≤ |K| := (le_abs_self _).trans
      ((hK (energy V) ⟨(Nat.cast_nonneg N).trans (energy_ge_count V),he'⟩).trans (le_abs_self _))
    linarith only [hw',(abs_le.mp hv).2]
  rw [h₀,he]
  funext V
  exact (mul_div_cancel₀ (F V) ha.ne').symm

end FengWangKac.Sharp
