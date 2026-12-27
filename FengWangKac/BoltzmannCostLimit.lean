import FengWangKac.BoltzmannExhaustion
import FengWangKac.KacDiagonalFatou

/-! # Lower semicontinuity with a varying positive reference -/

noncomputable section
open MeasureTheory Real Set Filter

namespace FengWangKac.Boltzmann

open JointEntropyPair Sharp
variable {n j k m : ℕ} {F : Configuration n → ℝ} {f : Velocity → ℝ}
variable {W : Rate} {hf : PositiveDensity f} {a A c C s L : ℝ}
variable {i l : Fin n}
open scoped ENNReal
variable {R T t : ℝ} {u : ℝ → Velocity → ℝ} {S : Set (Configuration n)}
variable {x : State n} {d M : ℝ} {b : Angular}
variable {K : ℝ} {G : Configuration n → ℝ}
open scoped Topology

theorem ell_split (x : ℝ) {y : ℝ} (hy : 0 < y) :
    ell x y = x * log x - x * log y - x + y := by
  by_cases hx : x = 0
  · simp [hx,ell]
  rw [ell,Real.log_div hx hy.ne',mul_sub]

theorem ell_limit {X Y : ℕ → ℝ} {z w : ℝ} (hx : Tendsto X atTop (𝓝 z))
    (hy : Tendsto Y atTop (𝓝 w)) (hw : 0 < w) :
    Tendsto (fun m => ell (X m) (Y m)) atTop (𝓝 (ell z w)) := by
  rw [ell_split z hw]
  refine (((((continuous_mul_log.tendsto z).comp hx).sub
    (hx.mul (hy.log hw.ne'))).sub hx).add hy).congr' ?_
  filter_upwards [hy.eventually (lt_mem_nhds hw)] with m hm
  exact (ell_split _ hm).symm

theorem cost_integrable (h : EntropyPair F G) : Integrable (fun V => ell (F V) (G V)) :=
  (h.integrable.sub h.integrable_left).add h.integrable_right

theorem entropy_of_cost (hi : Integrable (fun V => ell (F V) (G V)))
    (hm : (∫ V, F V) = 1) (hn : (∫ V, G V) = 1) : Integrable (entropyDensity F G) := by
  have hf := Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  have hg := Integrable.of_integral_ne_zero (hn.trans_ne one_ne_zero)
  apply ((hi.sub hg).add hf).congr
  filter_upwards with V
  simp [ell,entropyDensity]

theorem integral_cost (h : EntropyPair F G) :
    (∫ V, ell (F V) (G V)) = ∫ V, entropyDensity F G V := by
  change (∫ V, entropyDensity F G V - F V + G V) = _
  rw [integral_add (f := fun V => entropyDensity F G V - F V) (h.integrable.sub h.integrable_left) h.integrable_right,
    integral_sub h.integrable h.integrable_left,h.mass,h.reference_mass,sub_add_cancel]

theorem entropy_ae_limit {P Q : ℕ → Configuration n → ℝ} {B : ℕ → ℝ} {b : ℝ}
    (hn : 2 ≤ n) (hi : ∀ m, EntropyPair (P m) (Q m))
    (hx : ∀ᵐ V ∂volume, Tendsto (fun m => P m V) atTop (𝓝 (F V)))
    (hy : ∀ᵐ V ∂volume, Tendsto (fun m => Q m V) atTop (𝓝 (G V)))
    (hf : (∫ V, F V) = 1) (hg : (∫ V, G V) = 1) (hp : ∀ᵐ V ∂volume, 0 < G V)
    (hb : ∀ m, normalizedEntropy (P m) (Q m) ≤ B m) (hl : Tendsto B atTop (𝓝 b)) :
    EntropyPair F G ∧ normalizedEntropy F G ≤ b := by
  let g := fun m V => ell (P m V) (Q m V)
  have ht : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h0 : 0 ≤ b := ge_of_tendsto' hl fun m => (hi m).entropy_nonneg.trans (hb m)
  have hm : liminf (fun m => ENNReal.ofReal (∫ V, g m V)) atTop ≤
      ENNReal.ofReal (n*b) := by
    have hh := (ENNReal.continuous_ofReal.tendsto _).comp (hl.const_mul (n:ℝ))
    refine (liminf_le_liminf ?_).trans_eq hh.liminf_eq
    filter_upwards with m
    apply ENNReal.ofReal_le_ofReal
    rw [show (∫ V, g m V) = _ from integral_cost (hi m)]
    exact (inv_mul_le_iff₀ ht).mp (hb m)
  have hh : ∀ m, 0 ≤ᵐ[volume] g m := by
    intro m
    filter_upwards [(hi m).nonneg,(hi m).pos] with V h₁ h₂ using ell_nonneg h₁ h₂
  have hc : ∀ᵐ V ∂volume, Tendsto (fun m => g m V) atTop (𝓝 (ell (F V) (G V))) := by
    filter_upwards [hx,hy,hp] with V h₁ h₂ h₃ using ell_limit h₁ h₂ h₃
  obtain ⟨hI,hu⟩ := KacDiagonal.fatou_limit (X := g) (fun m => cost_integrable (hi m)) hh hc
    (hm.trans_lt ENNReal.ofReal_lt_top)
  have hF : ∀ᵐ V ∂volume, 0 ≤ F V := by
    filter_upwards [hx,ae_all_iff.mpr (fun m => (hi m).nonneg)] with V hv hw
    exact ge_of_tendsto' hv hw
  have h : EntropyPair F G := ⟨hF,hp,hf,hg,entropy_of_cost hI hf hg⟩
  refine ⟨h,(inv_mul_le_iff₀ ht).mpr ?_⟩
  rw [← integral_cost h]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ht.le h0)).mp (hu.trans hm)

end FengWangKac.Boltzmann
