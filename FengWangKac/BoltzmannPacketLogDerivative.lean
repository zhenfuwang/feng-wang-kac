import FengWangKac.BoltzmannPacketRelative

/-! # Logarithmic derivatives above a positive floor -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : Velocity → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}
variable {U' V' a' b' c' d' : Configuration n}
variable {P₁ P₂ : Pair → ℝ} {A₁ A₂ : Set Pair} {T₁ T₂ : ℝ} {x₀ y₀ z₀ : Velocity}
open scoped ContDiff
variable {H₁ H₂ H₃ : Set Velocity} {A₃ A₄ : Set Pair}

namespace Packets
open Matching
variable {j₀ k₀ : ℕ} {ε₀ δ₀ : ℝ}
open InformationTheory
variable {π₁ : ℕ → ℝ → Measure Velocity} {X : ∀ n, 2 ≤ n → ℝ → State n}
variable {U₁ U₂ : Set ℝ} {S₁ S₂ : Set Direction}
variable {μ₁ μ₂ μ₃ μ₄ : Measure Velocity} {G₁ G₂ : Pair → ℝ} {A₀ : ℝ}
variable {curve : ℝ → Measure Velocity}
variable {N j₁ m₁ : ℕ} {w₀ f₁ f₂ f₃ : ℝ → Velocity → ℝ} {P₀ P₃ : ℝ → Velocity → E}
variable {x₃ : Velocity} {b₀' : ℝ}
variable {Λ Λ₁ Λ₂ : Measure (ℝ × Velocity)} {a₁ : ℝ × Velocity}

theorem log_derivatives (hf : ContDiff ℝ 2 f) (hp : ∀ v, 0 < f v)
    (h₁ : ∀ v, ‖fderiv ℝ f v‖ ≤ K₁ * bracket v * f v)
    (h₂ : ∀ v, ‖fderiv ℝ (fderiv ℝ f) v‖ ≤ K₂ * bracket v^2 * f v) :
    (∀ v, ‖fderiv ℝ (logDensity f) v‖ ≤ K₁ * bracket v) ∧
    (∀ v, ‖fderiv ℝ (fderiv ℝ (logDensity f)) v‖ ≤ (K₂ + K₁^2) * bracket v^2) := by
  have hd := hf.differentiable (by norm_num)
  have he : fderiv ℝ (logDensity f) = fun v => (f v)⁻¹ • fderiv ℝ f v :=
    funext fun v => ((hd v).hasFDerivAt.log (hp v).ne').fderiv
  rw [he]
  constructor
  · intro v
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (hp v)).le,inv_mul_eq_div,
      div_le_iff₀ (hp v)]
    exact h₁ v
  intro v
  have hv := hp v
  have hi : HasFDerivAt (fun x => (f x)⁻¹)
      (-(f v ^ 2)⁻¹ • fderiv ℝ f v) v := by
    convert (hasDerivAt_inv hv.ne').comp_hasFDerivAt v (hd v).hasFDerivAt using 1
  have hdd := (hf.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl
  refine (derivative_smul hi.differentiableAt (hdd v)).trans ?_
  rw [hi.fderiv,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (by positivity : 0 < (f v ^ 2)⁻¹),
    abs_of_pos (inv_pos.mpr hv),mul_assoc,← sq,add_mul]
  apply add_le_add
  · rw [inv_mul_eq_div,div_le_iff₀ hv]
    exact h₂ v
  rw [inv_mul_eq_div,div_le_iff₀ (by positivity : 0 < f v^2),← mul_pow,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h₁ v) _

end Packets

end FengWangKac.Boltzmann
