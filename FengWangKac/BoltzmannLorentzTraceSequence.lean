import FengWangKac.BoltzmannCriticalTraceEquivalence

/-! # Summability for a geometric tail recursion -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LorentzTrace
open CriticalTrace
open LocalMass LocalMass.Interior CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {π₁ : CapMass.Powers κ ν₀ j}
variable {P₃ : ℕ → ℝ} {d₂ b₁ V W₁ E Q Y₁ K₂ L₀ L₁ : ℝ}
open LocalMass.Kato

open MassTime (radius_pos radius_one twice)
variable {F₂ : Velocity → ℝ} {Y₂ U₂ V₂ L₂ : ℕ → ℝ} {R₂ C₂ H₂ A₂ : ℝ}
variable {W₂ : ℕ → ℝ} {N₂ : ℕ}

theorem rpow_add (ha : 0 ≤ a) (hb : 0 ≤ b₁) (hq : 0 < q) :
    (a+b₁)^q ≤ (2*a)^q + (2*b₁)^q := by
  rcases le_total a b₁ with h|h
  · exact le_add_of_nonneg_of_le (by positivity)
      (Real.rpow_le_rpow (by positivity) (by linarith) hq.le)
  exact le_add_of_le_of_nonneg (Real.rpow_le_rpow (by positivity) (by linarith) hq.le)
    (by positivity)

theorem contract (ha : 0 ≤ a) (hb : 0 ≤ b₁) (hk : 2 ≤ κ) (hq : 1 ≤ q) :
    (a+(2:ℝ)^(-κ)*b₁)^q ≤ 2^q*a^q + (1/2)*b₁^q := by
  have hp := one_pos.trans_le hq
  refine (rpow_add ha (by positivity) hp).trans ?_
  rw [Real.mul_rpow (by norm_num) ha,← mul_assoc (2:ℝ) ((2:ℝ)^(-κ)),
    Real.mul_rpow (by positivity) hb]
  have ht : 2*(2:ℝ)^(-κ) ≤ 1/2 := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (neg_le_neg hk)
    norm_num [Real.rpow_neg] at hh ⊢
    linarith
  have h' := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ) < 1/2)
    (by norm_num) hq
  rw [Real.rpow_one] at h'
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow (by positivity) ht hp.le).trans h') (by positivity))

end LorentzTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
