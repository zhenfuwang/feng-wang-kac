import FengWangKac.BoltzmannPacketMixtures

/-! # Gaussian decay of the bounded family of compensating centers -/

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

theorem shift_energy (hw : ‖w‖ ≤ 8) (v : Velocity) :
    ‖v‖^2/2 ≤ ‖v-w‖^2 + 64 := by
  have h : ‖v‖ ≤ ‖v-w‖+8 := by linarith [norm_sub_norm_le v w]
  nlinarith [sq_nonneg (‖v-w‖-8),pow_le_pow_left₀ (norm_nonneg v) h 2]

theorem shifted_bound (ha : 0 < a) (he : 1/(2*a) = B) (hw : ‖w‖ ≤ 8) (v : Velocity) :
    thermal a w v ≤ bell (thermalScale a * exp (64*B)) (B/2) v := by
  rw [thermal,bell,bell,he,mul_assoc,← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (thermalScale_pos ha).le
  have hb : 0 ≤ B := he ▸ by positivity
  linarith [mul_le_mul_of_nonneg_left (shift_energy hw v) hb]

theorem core_upper (ha : 0 < a) (he : 1/(2*a) = B) (hz : ‖(-4:ℝ) • z‖ ≤ 8)
    (hw : ‖w‖ ≤ 8) (v : Velocity) :
    core a z w v ≤ bell (thermalScale a * exp (64*B)) (B/2) v := by
  unfold core
  linarith only [shifted_bound ha he (by simp : ‖(0:Velocity)‖ ≤ 8) v,
    shifted_bound ha he hz v,shifted_bound ha he hw v,shifted_bound ha he (by simpa : ‖-w‖ ≤ 8) v]

/-- A narrow Gaussian core plus a fixed positive multiple of all packets. -/
def Components (B : ℝ) (f : Velocity → ℝ) :=
  ∃ g : Velocity → ℝ, ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ Continuous g ∧
    (∀ v, 0 ≤ g v) ∧ (∀ v, g v ≤ bell C (B/2) v) ∧
    ∀ v, f v = g v + ε*tails B v

theorem candidate_components (h : Budget B ε m z A) (ha : 0 < a)
    (he : 1/(2*a) = B) (hw : ‖w‖ ≤ 8) : Components B (candidate B ε m a z w) := by
  have hm : 0 < (1+m)⁻¹ := by have := h.mass.1; positivity
  have ht := thermalScale_pos ha
  refine ⟨fun v => (1+m)⁻¹ * core a z w v,(1+m)⁻¹*ε,
    (1+m)⁻¹*(thermalScale a*exp (64*B)),mul_pos hm h.positive,by positivity,?_,?_,?_,?_⟩
  · unfold core
    exact continuous_const.mul (continuous_const.mul ((((continuous_thermal _ _).add
      (continuous_thermal _ _)).add (continuous_thermal _ _)).add (continuous_thermal _ _)))
  · intro v
    exact mul_nonneg hm.le ((show 0 ≤ bell (thermalScale a/4) (1/(2*a)) v by
      unfold bell; positivity).trans (core_floor ha z w v))
  · intro v
    rw [bell,mul_assoc]
    exact mul_le_mul_of_nonneg_left (core_upper ha he h.shift_bound hw v) hm.le
  · intro v
    rw [candidate,mul_add,mul_assoc]

end Packets

end FengWangKac.Boltzmann
