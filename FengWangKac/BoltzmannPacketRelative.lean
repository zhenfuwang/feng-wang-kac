import FengWangKac.BoltzmannPacketRemote

/-! # Relative derivative bounds for the mixture above a Gaussian floor -/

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

theorem floor_pos_of_bound (hc : 0 < c) (hf : ∀ v, bell c B v ≤ f v) (v : Velocity) :
    0 < f v := (mul_pos hc (exp_pos _)).trans_le (hf v)

theorem Relative.integrate (h : Relative B N P₀) (hB : 1 ≤ B) (hΛ : Sites Λ)
    (hc : 0 < c) (hf : ∀ v, bell c B v ≤ blend B Λ v) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v, ‖superpose Λ P₀ v‖ ≤ K*bracket v^N*blend B Λ v := by
  haveI := hΛ.finite
  obtain ⟨A,ha,hA⟩ := h
  obtain ⟨C,hc₁,hC⟩ := relative_majorant N hB
  refine ⟨A*(9^N + Λ.real univ*C/c),by positivity,fun v => ?_⟩
  let F (a : ℝ × Velocity) := 9^N*bracket v^N*shape B a.1 (v-a.2)
  let D := C*exp (-B*‖v‖^2)
  have hi : Integrable F Λ := ((regular_shape B).integrable hB hΛ v).const_mul _
  have hu : ∀ᵐ a ∂Λ, ‖P₀ a.1 (v-a.2)‖ ≤ A * (F a + D) := by
    filter_upwards [hΛ.support] with a hs
    exact (hA _ hs.scale _).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hC a hs v) ha)
  refine (norm_integral_le_of_norm_le ((hi.add'' (integrable_const D)).const_mul A) hu).trans ?_
  rw [integral_const_mul,integral_add hi (integrable_const D),integral_const,smul_eq_mul]
  have hh : Λ.real univ * D ≤ Λ.real univ*C/c * (bracket v^N*blend B Λ v) := by
    have hl := (hf v).trans (le_mul_of_one_le_left
      (floor_pos_of_bound hc hf v).le (one_le_pow₀ (bracket_ge_one v) (n := N)))
    rw [bell,mul_comm c] at hl
    unfold D
    rw [← mul_assoc,div_mul_eq_mul_div,le_div_iff₀ hc,mul_assoc (Λ.real univ*C)]
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hh) ha).trans_eq ?_
  unfold F
  rw [integral_const_mul]
  unfold blend superpose
  ring

theorem Sites.first (hΛ : Sites Λ) (hB : 1 ≤ B) (hc : 0 < c)
    (hf : ∀ v, bell c B v ≤ blend B Λ v) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v, ‖fderiv ℝ (blend B Λ) v‖ ≤ K*bracket v*blend B Λ v := by
  unfold blend
  rw [(regular_shape B).fderiv hB hΛ]
  simpa only [pow_one] using (first_relative hB).integrate hB hΛ hc hf

theorem Sites.second (hΛ : Sites Λ) (hB : 1 ≤ B) (hc : 0 < c)
    (hf : ∀ v, bell c B v ≤ blend B Λ v) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v, ‖fderiv ℝ (fderiv ℝ (blend B Λ)) v‖ ≤ K*bracket v^2*blend B Λ v := by
  unfold blend
  rw [(regular_shape B).fderiv hB hΛ,(regular_shape B).next.fderiv hB hΛ]
  exact (second_relative hB).integrate hB hΛ hc hf

end Packets

end FengWangKac.Boltzmann
