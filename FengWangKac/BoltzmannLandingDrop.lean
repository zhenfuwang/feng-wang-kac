import FengWangKac.BoltzmannLandingProfile

/-! # Pressure drop controls the next ball in the critical normalization -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}
namespace Landing
open Fisher.LocalCap
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch (Wide wide_scales plate)
open Partial Relaxation
variable {Y₁ η₁ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
variable {Ω : Set Velocity} {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {B₁ M₁ M₀ a₁ C₁ Z₁ W₀ W₁ b₂ k₂ K₁ H₅ τ₁ : ℝ} {n₂ n₃ k' : ℕ}
variable {O : Orthogonal} {ζ σ' σ₁' σ₂' : Direction} {o z' : Velocity}
local notation "spd" => Boltzmann.speed

theorem discount (hk : 2 ≤ κ) (hu : κ ≤ 3) :
    (1:ℝ)/16 ≤ 2^(-κ)-4^(-κ) := by
  have h₁ := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num)
    (neg_le_neg hu)
  have h₂ := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 4 by norm_num)
    (neg_le_neg hk)
  rw [Real.rpow_neg (by norm_num) 3,Real.rpow_ofNat] at h₁
  rw [Real.rpow_neg (by norm_num) 2,Real.rpow_ofNat] at h₂
  norm_num at h₁ h₂
  linarith

theorem price_drop (hf : Density f) (hr : 0 < r) (hk : 2 ≤ κ) (hu : κ ≤ 3)
    (x : Velocity) : r^(-κ)*mass f x (2*r)/16 ≤
      pressure f (2*r) κ x - pressure f (2*(2*r)) κ x := by
  have hk' : 0 < κ := by linarith
  have hr' : 0 < 2*r := by positivity
  have hr'' : 0 < 4*r := by positivity
  rw [show 2*(2*r) = 4*r by ring,pressure,pressure,
    ← integral_sub (cut_int hf hk' hr' x) (cut_int hf hk' hr'' x),
    mass,← integral_indicator measurableSet_closedBall,← integral_const_mul,← integral_div]
  refine integral_mono (((hf.integrable.indicator measurableSet_closedBall).const_mul _).div_const _)
    ((cut_int hf hk' hr' x).sub (cut_int hf hk' hr'' x)) fun w => ?_
  by_cases hw : w ∈ closedBall x (2*r)
  · rw [indicator_of_mem hw]
    rw [mem_closedBall,dist_eq_norm] at hw
    have hd := mul_le_mul_of_nonneg_right (discount hk hu)
      (mul_nonneg (show 0 ≤ r^(-κ) by positivity) (hf.nonneg w))
    rw [Interior.cut,Interior.cut,max_eq_left hw,max_eq_left (show ‖w-x‖ ≤ 4*r by linarith),
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le,
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hr.le]
    linarith only [hd]
  rw [indicator_of_notMem hw,mul_zero,zero_div,sub_nonneg]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
    (hr'.trans_le (le_max_left _ _)) (max_le_max (by linarith) le_rfl)
    (neg_nonpos.mpr hk'.le)) (hf.nonneg w)

end Landing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
