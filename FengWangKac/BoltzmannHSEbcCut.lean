import FengWangKac.BoltzmannHSEbbHolder

/-! # Truncated inverse powers from coarser ball mass bounds -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}


namespace Interior

def cut (f : Velocity → ℝ) (x : Velocity) (μ r : ℝ) (v : Velocity) :=
  f v * (max r ‖v-x‖)^(-μ)

def invCost (C α μ : ℝ) :=
  C * (1/2:ℝ)^(-μ) / (1-(1/2:ℝ)^(α-μ))

def BallGrowth (f : Velocity → ℝ) (x : Velocity) (r C α : ℝ) : Prop :=
  ∀ R > (0:ℝ), r ≤ R → (∫ v in closedBall x R, f v) ≤ C*R^α

theorem invCost_nn (hc : 0 ≤ C) (ha : μ < α) : 0 ≤ invCost C α μ :=
  div_nonneg (by positivity) (sub_nonneg.mpr (ratio_lt (sub_pos.mpr ha)).le)

theorem invCost_step (h : μ < α) (hR : 0 < R) (C : ℝ) :
    (R/2)^(-μ)*(C*R^α) + invCost C α μ*(R/2)^(α-μ) =
      invCost C α μ * R^(α-μ) := by
  have hh := sub_pos.mpr (ratio_lt (sub_pos.mpr h))
  rw [show R/2 = 1/2*R by ring,Real.mul_rpow (by norm_num) hR.le,
    Real.mul_rpow (by norm_num) hR.le,Real.rpow_neg hR.le,Real.rpow_sub hR]
  unfold invCost
  field_simp
  ring

theorem cut_meas (hf : Density f) (x : Velocity) (μ r : ℝ) :
    Measurable (cut f x μ r) :=
  hf.measurable.mul ((measurable_const.max (measurable_id.sub measurable_const).norm).pow_const _)

theorem cut_nn (hf : Density f) (x : Velocity) (μ r : ℝ) (v : Velocity) :
    0 ≤ cut f x μ r v :=
  mul_nonneg (hf.nonneg _) (Real.rpow_nonneg ((norm_nonneg _).trans (le_max_right _ _)) _)

theorem cut_inside (hf : Density f) (hμ : 0 < μ) (hs : 0 < s)
    (he : s ≤ max r ‖v-x‖) :
    cut f x μ r v ≤ s^(-μ)*f v := by
  rw [cut,mul_comm]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos hs he (by linarith)) (hf.nonneg _)

theorem cut_int (hf : Density f) (hμ : 0 < μ) (hr : 0 < r) (x : Velocity) :
    Integrable (cut f x μ r) :=
  (hf.integrable.const_mul (r^(-μ))).mono' (cut_meas hf x μ r).aestronglyMeasurable
    (ae_of_all _ fun v => (Real.norm_of_nonneg (cut_nn hf x μ r v)).le.trans
      (cut_inside hf hμ hr (le_max_left _ _)))

end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
