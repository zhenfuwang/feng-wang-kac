import FengWangKac.BoltzmannCriticalBandMass
import FengWangKac.BoltzmannHSEcpPressure

/-! # Truncation of the pressure and the exterior collision integral -/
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
namespace CriticalBand
variable {η₁ η₂ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
open LocalMass.Interior

theorem pressure_nn (hf : Density f) (r κ : ℝ) (x : Velocity) :
    0 ≤ pressure f r κ x :=
  integral_nonneg (cut_nn hf x κ r)

theorem pressure_eq (hf : Density f) (hk : 0 < κ) (hr : 0 < r) (x : Velocity) :
    pressure f r κ x = (∫ v in closedBall x r, f v)*r^(-κ) +
      ∫ v, CapMass.outer f x κ r v := by
  rw [pressure, ← integral_add_compl measurableSet_closedBall (cut_int hf hk hr x),
    CapMass.outer,integral_indicator measurableSet_closedBall.compl, ← integral_mul_const]
  congr 1
  · refine setIntegral_congr_fun measurableSet_closedBall ?_
    intro v hv
    rw [mem_closedBall,dist_eq_norm] at hv
    rw [Interior.cut,max_eq_left hv]
  · refine setIntegral_congr_fun measurableSet_closedBall.compl ?_
    intro v hv
    rw [mem_compl_iff,mem_closedBall,dist_eq_norm,not_le] at hv
    rw [Interior.cut,LocalMass.Interior.kernel,max_eq_right hv.le]

theorem Mass.truncate (hm : Mass f κ K) (hk : 0 < κ) (hr : 0 < r) (x : Velocity) :
    pressure f r κ x ≤ K + ∫ v, CapMass.outer f x κ r v := by
  rw [pressure_eq hm.density hk hr]
  refine add_le_add (le_trans (mul_le_mul_of_nonneg_right (hm.ball r hr x)
    (by positivity)) ?_) le_rfl
  rw [mul_assoc,← Real.rpow_add hr,add_neg_cancel,Real.rpow_zero,mul_one]

end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
