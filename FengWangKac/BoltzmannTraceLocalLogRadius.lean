import FengWangKac.BoltzmannTraceLocalGlobal

/-! # Fitting a finite number of radius steps below the starting scale -/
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
namespace Single
open Partial
variable {n₂ n₃ n₄ : ℕ}

theorem radius (hr : 0 < r) (hρ : ρ ∈ Ioc (0:ℝ) 1) (hq : 0 ≤ q)
    (hi : (i:ℝ)*ρ^(-1:ℝ) + 4 + (q+3)*ρ^(-1:ℝ) ≤ -Real.log r) :
    (ρ^(-1:ℝ))^i*(4*r) ≤ ρ^(q+3) := by
  have hρ' := hρ.1
  have h₁ := Real.log_le_sub_one_of_pos (show 0 < ρ^(-1:ℝ) by positivity)
  have h₂ : -Real.log ρ ≤ ρ^(-1:ℝ) := by
    rw [Real.log_rpow hρ.1] at h₁
    linarith
  have h₃ : Real.log 4 ≤ 4 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Real.log_mul (by positivity) hr.ne',Real.log_rpow hρ.1,Real.log_rpow hρ.1]
  linarith only [hi,h₃,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) i),
    mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ q+3)]

theorem steps_fit (hr : 0 < r) (hρ : ρ ∈ Ioc (0:ℝ) 1) (hq : 0 ≤ q) (hX : 0 ≤ X)
    (h : (X+1)*ρ^(-1:ℝ) + 4 + (q+3)*ρ^(-1:ℝ) ≤ -Real.log r) :
    ∃ i : ℕ, X < i ∧ (ρ^(-1:ℝ))^i*(4*r) ≤ ρ^(q+3) := by
  refine ⟨⌊X⌋₊+1,?_,radius hr hρ hq ?_⟩
  · rw [Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one X
  have hh := hρ.1
  apply le_trans _ h
  rw [Nat.cast_add,Nat.cast_one]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right
    (add_le_add (Nat.floor_le hX) le_rfl) (by positivity)) le_rfl) le_rfl

end Single
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
