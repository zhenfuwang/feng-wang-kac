import FengWangKac.BoltzmannAppendixTransportFactors

/-! # Normalized first and second derivatives of the radial collision kernel -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
namespace Transport
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}
variable {V₁ V₂ V₃ X₀ : Velocity} {F₀ F₁ F₂ : Frame} {x₁ x₂ z₀ : Spin} {r₁ r₂ α₁ α₂ N : ℝ}
variable {a₁ a₂ b₁ b₂ : Velocity} {𝒜 𝒝 : Bilinear} {𝒢 ℋ : Covector}
variable {ζ ι D₀ D₁ D₂ G₀ G₁ G₂ A₀ A₁ A₂ : ℝ}

def radialOne (γ : ℝ) (x : Spin) (ξ : Velocity) :=
  γ * ⟪ξ,ray x.2⟫_ℝ / x.1

def radialTwo (γ : ℝ) (x : Spin) (ξ η : Velocity) :=
  γ * (⟪ξ,η⟫_ℝ + (γ-2) * ⟪ξ,ray x.2⟫_ℝ * ⟪η,ray x.2⟫_ℝ) / x.1^2

theorem unit_inner (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) : |⟪ξ,η⟫_ℝ| ≤ 1 :=
  (abs_real_inner_le_norm _ _).trans_eq (by rw [hξ,hη,one_mul])

theorem exponent_le (hγ : VerySoft γ) : |γ| ≤ 3 :=
  abs_le.mpr ⟨hγ.1.le,hγ.nonpos.trans (by norm_num)⟩

theorem radialOne_le (hγ : VerySoft γ) (hx : 0 < z₀.1) (hξ : ‖ξ‖ = 1) :
    |radialOne γ z₀ ξ| ≤ 3 / z₀.1 := by
  rw [radialOne,abs_div,abs_mul,abs_of_pos hx]
  exact div_le_div_of_nonneg_right
    ((mul_le_of_le_one_right (abs_nonneg _) (unit_inner hξ (ray_norm _))).trans
      (exponent_le hγ)) hx.le

theorem radialTwo_le (hγ : VerySoft γ) (z : Spin) (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) :
    |radialTwo γ z ξ η| ≤ 18 / z.1^2 := by
  rw [radialTwo,abs_div,abs_mul,abs_of_nonneg (sq_nonneg z.1)]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have hh : |γ-2| ≤ 5 := by rw [abs_le]; constructor <;> linarith only [hγ.1,hγ.2]
  refine (mul_le_mul (exponent_le hγ) (abs_add_le _ _) (abs_nonneg _) (by norm_num)).trans ?_
  rw [abs_mul,abs_mul]
  have he := mul_le_of_le_one_right (abs_nonneg (γ-2)) (unit_inner hξ (ray_norm z.2))
  have hl := mul_le_of_le_one_right
    (mul_nonneg (abs_nonneg (γ-2)) (abs_nonneg ⟪ξ,ray z.2⟫_ℝ)) (unit_inner hη (ray_norm z.2))
  linarith only [unit_inner hξ hη,hh,he,hl]

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
