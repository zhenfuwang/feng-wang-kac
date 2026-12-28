import FengWangKac.SharpStochasticFlow
import FengWangKac.SharpSobolevSmoothing

/-! # Stochastic realization of the mollified comparison system -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac.Sharp

variable {L J K T B t : ℝ} {n : ℕ} {f g : Velocity → ℝ}
variable {u b : ℝ → Velocity → ℝ}
variable {l U G H h p : ℝ} {v x y : Velocity} {a : InitialBounds}

open KacProcess

theorem Slice.stochastic (hs : Slice l L G H f) (hn : 0 < n) :
    ∃ P : ℝ → Configuration n → ℝ, IsWeakKacSolution P ∧ P 0 = tensorDensity f ∧
      UniqueWeakKacFrom P ∧ EnergyLocallyBounded P ∧ StochasticLaw hs.profile.toPositiveDensity P := by
  let D := max L l⁻¹
  have hD : 0 < D := hs.upper.trans_le (le_max_left _ _)
  have he : D⁻¹ ≤ l := (inv_le_comm₀ hD hs.lower).mpr (le_max_right _ _)
  refine sde_of_gaussian hn hs.profile.toPositiveDensity hD ?_
  intro v
  refine (hs.profile.pointwise_bounds hs.regular.continuous v).2.trans
    (mul_le_mul (le_max_left _ _) (exp_le_exp.mpr ?_) (exp_pos _).le hD.le)
  rw [div_eq_mul_inv,neg_mul,neg_mul,mul_comm _ D⁻¹]
  exact neg_le_neg (mul_le_mul_of_nonneg_right he (sq_nonneg _))

theorem SobolevFlow.smoothed_stochastic (hu : SobolevFlow (u 0) u)
    (hd : SobolevData L J K (u 0)) (hL : 0 < L) (hJ : 0 < J) (hK : 0 < K)
    (hn : 0 < n) (hh : 0 < h) (hh' : h ≤ 1) :
    ∃ (hp : PositiveDensity (smooth h (u 0))) (P : ℝ → Configuration n → ℝ),
      IsWeakKacSolution P ∧ P 0 = tensorDensity (smooth h (u 0)) ∧
      UniqueWeakKacFrom P ∧ EnergyLocallyBounded P ∧ StochasticLaw hp P := by
  obtain ⟨_,_,_,_,_,_,_,_,hr⟩ := smoothing_of_sobolev hL hJ hK
  have hs := ((hr u hd hu h hh hh').1 0 le_rfl).1
  exact ⟨_,hs.stochastic hn⟩

end FengWangKac.Sharp
