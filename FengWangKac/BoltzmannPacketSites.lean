import FengWangKac.BoltzmannPacketScore

/-! # Location measures with an integrable exponential scale weight -/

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

structure Site (a : ℝ × Velocity) : Prop where
  scale : 0 ≤ a.1
  upper : ‖a.2‖ ≤ a.1 + 8
  lower : a.1 ≤ 2*‖a.2‖

def charge (a : ℝ × Velocity) := exp (a.1^2/2)

structure Sites (Λ : Measure (ℝ × Velocity)) : Prop where
  finite : IsFiniteMeasure Λ
  support : ∀ᵐ a ∂Λ, Site a
  weight : Integrable charge Λ

def superpose (Λ : Measure (ℝ × Velocity)) (P : ℝ → Velocity → E) (v : Velocity) :=
  ∫ a, P a.1 (v-a.2) ∂Λ

theorem charge_one (a : ℝ × Velocity) : 1 ≤ charge a := one_le_exp (by positivity)

theorem Site.norm_le (ha : Site a₁) (v : Velocity) :
    ‖v‖ ≤ 8 * size a₁.1 (v-a₁.2) := by
  have hx := norm_add_le (v-a₁.2) a₁.2
  rw [sub_add_cancel] at hx
  unfold size
  linarith only [hx,ha.upper,ha.scale,norm_nonneg (v-a₁.2)]

theorem site_budget (hB : 1 ≤ B) {a : ℝ × Velocity} (ha : Site a) (v : Velocity) :
    size a.1 (v-a.2)^2/32 + ‖v‖^2/512 - (B*‖v-a.2‖^2 + root a.1 (v-a.2))
      ≤ a.1^2/2 + 1 := by
  have hx := pow_le_pow_left₀ (norm_nonneg v) (ha.norm_le v) 2
  have hy : size a.1 (v-a.2)^2 ≤ 3*(1+a.1^2+‖v-a.2‖^2) := by
    unfold size
    linarith only [sq_nonneg (a.1-1),sq_nonneg (‖v-a.2‖-1),sq_nonneg (a.1-‖v-a.2‖)]
  have hz := mul_le_mul_of_nonneg_right hB (sq_nonneg ‖v-a.2‖)
  linarith only [hx,hy,hz,root_one a.1 (v-a.2),sq_nonneg ‖v-a.2‖,sq_nonneg a.1]

theorem polynomial_gaussian (k : ℕ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → x^k ≤ C * exp (a*x^2) := by
  obtain ⟨R,hR⟩ := eventually_atTop.1 (polynomial_absorb k 1 ha one_pos)
  refine ⟨(max R 1)^k,by positivity,fun x hx => ?_⟩
  by_cases he : R ≤ x
  · have h := hR x he
    rw [one_mul,neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul] at h
    exact h.trans (le_mul_of_one_le_left (exp_pos _).le (one_le_pow₀ (le_max_right _ _)))
  exact (pow_le_pow_left₀ hx ((not_le.mp he).le.trans (le_max_left _ _)) k).trans
    (le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity)))

end Packets

end FengWangKac.Boltzmann
