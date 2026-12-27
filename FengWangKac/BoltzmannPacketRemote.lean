import FengWangKac.BoltzmannPacketOrders

/-! # Absorbing distant packet derivatives into the fixed central Gaussian -/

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

theorem Site.size_le (ha : Site a₁) (v : Velocity) :
    size a₁.1 (v-a₁.2) ≤ 3*bracket v + 3*‖v-a₁.2‖ := by
  have h := norm_sub_le v (v-a₁.2)
  rw [sub_sub_cancel] at h
  unfold size
  linarith only [ha.lower,h,bracket_ge_one v,norm_le_bracket v]

theorem Site.far (ha : Site a₁) (hB : 1 ≤ B) (v : Velocity)
    (hd : 9*bracket v < size a₁.1 (v-a₁.2)) :
    exp (1/100*size a₁.1 (v-a₁.2)^2) * shape B a₁.1 (v-a₁.2) ≤ exp (-B*‖v‖^2) := by
  rw [shape,← exp_add,exp_le_exp]
  have hp := size_pos ha.scale (v-a₁.2)
  have h := ha.size_le v
  have hx : 2*‖v‖ ≤ ‖v-a₁.2‖ := by linarith only [norm_le_bracket v,h,hd]
  have hs : size a₁.1 (v-a₁.2) ≤ 5*‖v-a₁.2‖ := by linarith only [h,hd,norm_nonneg (v-a₁.2)]
  have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx 2) (zero_le_one.trans hB)
  linarith only [ht,mul_le_mul_of_nonneg_right hB (sq_nonneg ‖v-a₁.2‖),
    pow_le_pow_left₀ hp.le hs 2,root_pos a₁.1 (v-a₁.2),sq_nonneg ‖v-a₁.2‖]

theorem relative_majorant (k : ℕ) (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ × Velocity, Site a → ∀ v,
      size a.1 (v-a.2)^k * shape B a.1 (v-a.2) ≤
        9^k*bracket v^k*shape B a.1 (v-a.2) + C*exp (-B*‖v‖^2) := by
  obtain ⟨C,hc,hh⟩ := polynomial_gaussian k (by norm_num : (0:ℝ) < 1/100)
  refine ⟨C,hc.le,fun a ha v => ?_⟩
  have hp := shape_pos B a.1 (v-a.2)
  have hu := size_pos ha.scale (v-a.2)
  have hb := bracket_pos v
  rcases le_or_gt (size a.1 (v-a.2)) (9*bracket v) with he|he
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.le he k) hp.le
  refine le_add_of_nonneg_of_le (by positivity) ?_
  refine (mul_le_mul_of_nonneg_right (hh _ hu.le) hp.le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (ha.far hB v he) hc.le

end Packets

end FengWangKac.Boltzmann
