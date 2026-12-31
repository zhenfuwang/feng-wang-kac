import FengWangKac.BoltzmannHSEmFisher
import FengWangKac.BoltzmannHSLhHardy

/-! # An exterior cubic estimate for the inverse radial field -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Critical
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}

namespace Moderate
open Fisher.LocalCap

variable {i : Fin 3} {v₀ : Velocity} {P Q I J H Y m : ℝ}

def remote (v₀ : Velocity) (R : ℝ) (v : Velocity) :=
  (R^3)⁻¹ * exterior (-9/2) (R⁻¹ • (v-v₀))

theorem remote_nonneg (v₀ : Velocity) (hR : 0 < R) (v : Velocity) :
    0 ≤ remote v₀ R v := mul_nonneg (by positivity) (exterior_nonneg _ _)

def remoteCost := ∫ z, exterior (-9/2) z

theorem remoteCost_nonneg : 0 ≤ remoteCost := integral_nonneg (exterior_nonneg _)

theorem remote_expected (hR : 0 < R) (v₀ : Velocity) :
    Expected volume (remote v₀ R) remoteCost := by
  have hi := (exterior_integrable (by norm_num : (-9/2:ℝ) < -3)).comp_smul (inv_ne_zero hR.ne')
  have he : Expected volume (fun z => exterior (-9/2) (R⁻¹ • z))
      (R^3*remoteCost) := by
    refine ⟨hi,?_⟩
    rw [Measure.integral_comp_smul_of_nonneg volume _ _ (hR := (inv_pos.mpr hR).le),smul_eq_mul]
    simp only [Velocity,finrank_euclideanSpace_fin,inv_pow,inv_inv,remoteCost,le_refl]
  have hh : Expected volume (fun v => exterior (-9/2) (R⁻¹ • (v-v₀)))
      (R^3*remoteCost) := by
    refine ⟨hi.comp_sub_right v₀,?_⟩
    rw [integral_sub_right_eq_self (fun z => exterior (-9/2) (R⁻¹ • z))]
    exact he.le
  exact (hh.scale (by positivity : 0 ≤ (R^3)⁻¹)).trans
    (by rw [inv_mul_cancel_left₀ (by positivity : R^3 ≠ 0)])

theorem far_young (hy : 0 ≤ y) (hx : 0 < x) :
    x ^ (-3:ℝ) * y ≤ x ^ (-9/2:ℝ) + y^3 := by
  have hu : (x ^ (-3/2:ℝ))^2 = x ^ (-3:ℝ) := by
    rw [← Real.rpow_mul_natCast hx.le]
    norm_num
  have hv : x ^ (-3:ℝ) * x ^ (-3/2:ℝ) = x ^ (-9/2:ℝ) := by
    rw [← Real.rpow_add hx]
    norm_num
  rcases le_total y (x ^ (-3/2:ℝ)) with hh|hh
  · exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ x^(-3:ℝ))).trans
      (hv.trans_le (le_add_of_nonneg_right (by positivity)))
  rw [← hu]
  exact le_add_of_nonneg_of_le (by positivity)
    ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh 2) hy).trans_eq
      (pow_succ _ 2).symm)

theorem remote_bound (hy : 0 ≤ y) (hR : 0 < R) (hv : v ∉ closedBall v₀ R) :
    R * ‖v-v₀‖^(-3:ℝ) * y ≤ remote v₀ R v + y^3 := by
  have hz : R < ‖v-v₀‖ := by rwa [mem_closedBall,dist_eq_norm,not_le] at hv
  have hm : 1 < R⁻¹ * ‖v-v₀‖ := by
    rw [inv_mul_eq_div,one_lt_div hR]
    exact hz
  have hh := far_young (mul_nonneg hR.le hy) (zero_lt_one.trans hm)
  rw [remote,exterior,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hR).le,
    indicator_of_mem (show R⁻¹ * ‖v-v₀‖ ∈ Ioi (1/2:ℝ) from lt_trans (by norm_num) hm)]
  have hu : (R⁻¹ * ‖v-v₀‖)^(-3:ℝ) = R^3 * ‖v-v₀‖^(-3:ℝ) := by
    rw [Real.mul_rpow (by positivity) (norm_nonneg _),Real.inv_rpow hR.le,Real.rpow_neg hR.le]
    norm_cast
    simp
  rw [hu,mul_pow] at hh
  rw [← mul_le_mul_iff_right₀ (pow_pos hR 3)]
  rw [mul_add,mul_inv_cancel_left₀ (by positivity : R^3 ≠ 0)]
  linarith only [hh]

end Moderate


end FengWangKac.Boltzmann.Continuation.Critical
