import FengWangKac.BoltzmannPacketSchwartz

/-! # First and second ordinary derivatives relative to the profile itself -/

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

def Relative (B : ℝ) (k : ℕ) (P : ℝ → Velocity → E) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 ≤ R → ∀ x, ‖P R x‖ ≤ C * size R x^k * shape B R x

theorem score_linear (hB : 1 ≤ B) (hr : 0 ≤ R) (x : Velocity) :
    ‖scoreForm B R x‖ ≤ (2*B+1)*size R x := by
  have hp := zero_le_one.trans hB
  refine (score_norm hp hr x).trans ?_
  unfold size
  linarith only [hp,hr,norm_nonneg x,mul_nonneg hp hr]

theorem score_quadratic (hB : 1 ≤ B) (hr : 0 ≤ R) (x : Velocity) :
    ‖fderiv ℝ (scoreForm B R) x‖ ≤ (2*B+2)*size R x^2 := by
  have hp := zero_le_one.trans hB
  have hl := one_le_pow₀ (size_one hr x) (n := 2)
  have hh : R ≤ size R x := by unfold size; linarith [norm_nonneg x]
  refine (score_deriv_norm hp R x).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hl hp,pow_le_pow_left₀ hr hh 2]

theorem shape_first (hB : 1 ≤ B) (hr : 0 ≤ R) (x : Velocity) :
    ‖fderiv ℝ (shape B R) x‖ ≤ (2*B+1)*size R x*shape B R x := by
  rw [(shape_deriv B R x).fderiv,norm_smul,Real.norm_of_nonneg (shape_pos B R x).le,mul_comm]
  exact mul_le_mul_of_nonneg_right (score_linear hB hr x) (shape_pos _ _ _).le

theorem first_relative (hB : 1 ≤ B) : Relative B 1 (fun R => fderiv ℝ (shape B R)) :=
  ⟨2*B+1,by linarith,fun _ hr x => by rw [pow_one]; exact shape_first hB hr x⟩

theorem second_relative (hB : 1 ≤ B) :
    Relative B 2 (fun R => fderiv ℝ (fderiv ℝ (shape B R))) := by
  refine ⟨2*B+2+(2*B+1)^2,by nlinarith,fun R hr x => ?_⟩
  have he : fderiv ℝ (shape B R) = fun v => shape B R v • scoreForm B R v :=
    funext fun v => (shape_deriv B R v).fderiv
  dsimp only
  rw [he]
  have hd := derivative_smul (shape_deriv B R x).differentiableAt
    ((score_smooth B R).differentiable (by simp) x)
  rw [abs_of_pos (shape_pos B R x)] at hd
  have hp := shape_pos B R x
  have hs := size_pos hr x
  have h₁ := mul_le_mul_of_nonneg_left (score_quadratic hB hr x) hp.le
  have hb : 0 < B := by linarith
  have h₂ := mul_le_mul (shape_first hB hr x) (score_linear hB hr x) (norm_nonneg _) (by positivity)
  exact (hd.trans (add_le_add h₁ h₂)).trans_eq (by ring)

end Packets

end FengWangKac.Boltzmann
