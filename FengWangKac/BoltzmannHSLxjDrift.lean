import FengWangKac.BoltzmannHSLxjTaylor

/-! # Remainder control for sublinear observable drifts -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Transport
open MeasureTheory
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type} {Ω : Type} [MeasurableSpace Ω]
variable {K L M T R C D ε η δ r s t u : ℝ} {y z v w : E}

variable {a : ℝ → H} {A : Coordinates H E}

variable [FiniteDimensional ℝ E] {F : E → ℝ}

theorem drift_remainder (A : Coordinates H E) (hF : ContDiff ℝ 1 F)
    (hL : 0 ≤ L) (hl : ∀ y z, F y ≤ F z + L*‖y-z‖) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc 0 δ, ∀ h,
      F (A.obs h - t • A.drift h) ≤ F (A.obs h) +
        t*(ε*(1+A.cost h) - fderiv ℝ F (A.obs h) (A.drift h)) := by
  have hLip : LipschitzWith ⟨L,hL⟩ F := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    rw [Real.dist_eq,dist_eq_norm]
    change |F y - F z| ≤ L*‖y-z‖
    exact abs_sub_le_iff.mpr ⟨by linarith [hl y z],
      by have h := hl z y; rw [norm_sub_rev z y] at h; linarith⟩
  obtain ⟨K,hK,hb⟩ := A.tail (show 0 < ε/(2*L+1) by positivity)
  obtain ⟨R,_,hr⟩ := A.bound
  obtain ⟨d,hd,hu⟩ := uniform_first hF R (show 0 < ε/K by positivity)
  refine ⟨d/K,by positivity,fun t ht h => ?_⟩
  have ht₀ := ht.1
  have hm : ‖t • A.drift h‖ = t*‖A.drift h‖ := by rw [norm_smul,Real.norm_of_nonneg ht₀]
  by_cases hs : ‖A.drift h‖ ≤ K
  · have hs' : t*‖A.drift h‖ ≤ d :=
      (mul_le_mul_of_nonneg_left hs ht₀).trans ((le_div_iff₀ hK).mp ht.2)
    have hp := (le_abs_self _).trans (hu _ _ (hr h) (hm.le.trans hs'))
    rw [map_smul,smul_eq_mul,hm] at hp
    have hf : ε/K*‖A.drift h‖ ≤ ε :=
      by simpa [hK.ne'] using mul_le_mul_of_nonneg_left hs (div_nonneg hε.le hK.le : 0 ≤ ε/K)
    linarith [mul_le_mul_of_nonneg_left hf ht₀, mul_nonneg (mul_nonneg ht₀ hε.le) (A.nonneg h)]
  have hp := hl (A.obs h - t • A.drift h) (A.obs h)
  rw [sub_right_comm,sub_self,zero_sub,norm_neg,hm] at hp
  have hf : fderiv ℝ F (A.obs h) (A.drift h) ≤ L*‖A.drift h‖ :=
    (le_abs_self _).trans ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hLip) (norm_nonneg _)))
  have hu := hb h (not_le.mp hs)
  rw [div_mul_eq_mul_div] at hu
  have hv := (le_div_iff₀ (by positivity : 0 < 2*L+1)).mp hu
  have hw : L*‖A.drift h‖ ≤ ε*(1+A.cost h) - fderiv ℝ F (A.obs h) (A.drift h) :=
    by linarith [norm_nonneg (A.drift h)]
  linarith [mul_le_mul_of_nonneg_left hw ht₀]

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem Coordinates.short_drift (A : Coordinates H E) (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc 0 δ, ∀ h, M*t*‖A.drift h‖ ≤ ε*(1+A.cost h) := by
  obtain ⟨K,hK,hb⟩ := A.sublinear 1 zero_lt_one
  refine ⟨ε/((M+1)*(K+1)),by positivity,fun t ht h => ?_⟩
  have hv := (le_div_iff₀ (by positivity : 0 < (M+1)*(K+1))).mp ht.2
  have hp : ‖A.drift h‖ ≤ (K+1)*(1+A.cost h) :=
    by nlinarith [hb h,A.nonneg h]
  have ht₀ := ht.1
  refine (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ M*t)).trans ?_
  have hq : M*t*(K+1) ≤ ε := by nlinarith [mul_nonneg ht₀ hK]
  linarith [mul_le_mul_of_nonneg_right hq (by linarith [A.nonneg h] : 0 ≤ 1+A.cost h)]

end Transport
end FengWangKac.Boltzmann
