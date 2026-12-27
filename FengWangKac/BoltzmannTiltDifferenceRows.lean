import FengWangKac.BoltzmannTiltDifferenceProduct

/-! # Finite differences of pair functions with a fixed external partner -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R D K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H P Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}
open Sums Sharp.Rosenthal
variable {M d₀ B₁ θ : ℝ} {F G : Configuration n → ℝ}

namespace Tilt
open Uniformization
variable {W W' W₀ : Rate} {γ ν₀ L₀ L₁ L₂ R₀ C₀ A₀ T₀ : ℝ} {β : ℝ → ℝ}
variable {V : Configuration n} {S : Set (Configuration n)}
variable {p₀ : Pair} {σ ω : Direction} {x₀ : State n}
variable {p₁ p₂ : Pair} {v₀ v₁ v₂ w₀ w₁ w₂ : Velocity} {b₀ : Angular}
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ d₁ d₂ d₃ : ℝ}
open scoped InnerProductSpace NNReal
variable {φ ψ : ℝ → Configuration n → ℝ} {z₀ : State n} {Φ Ψ : Configuration n → ℝ}
variable {u₀ : ℝ → Velocity → ℝ} {a₄ a₅ c₄ c₅ L₃ L₄ C₁ C₂ : ℝ}

theorem Differences.pull (h : Differences P M D) (F U : Pair → Pair)
    (hu : ∀ p, ‖U p‖ ≤ ‖p‖) (he : ∀ p q, F (p+q) = F p + U q) :
    Differences (fun p => P (F p)) M D := by
  have hm := h.first_nonneg
  have hd := h.mixed_nonneg
  refine ⟨hm,hd,fun p => h.positive _,fun p u hx => ?_,fun p u v hx hy => ?_⟩
  · rw [he]
    exact (h.first _ _ ((hu u).trans hx)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hu _) hm) (h.positive _))
  simp only [he]
  refine (h.mixed _ _ _ ((hu u).trans hx) ((hu v).trans hy)).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left (hu _) hd)
    (hu _) (norm_nonneg _) (by positivity)) (h.positive _)

theorem Differences.left (h : Differences P M D) (v : Velocity) :
    Differences (fun p : Pair => P (p.1,v)) M D := by
  apply h.pull (fun p => (p.1,v)) (fun p => (p.1,0))
  · intro p
    simp only [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
    exact le_max_left _ _
  intro p q
  exact Prod.ext rfl (add_zero _).symm

theorem Differences.right (h : Differences P M D) (v : Velocity) :
    Differences (fun p : Pair => P (p.2,v)) M D := by
  apply h.pull (fun p => (p.2,v)) (fun p => (p.2,0))
  · intro p
    simp only [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
    exact le_max_right _ _
  intro p q
  exact Prod.ext rfl (add_zero _).symm

end Tilt

end Matching

end FengWangKac.Boltzmann
