import FengWangKac.BoltzmannAppendixScorePrimitive

/-! # First and second recoil remainders that cancel both inverse radial powers -/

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
variable {Φ Ψ Φ₁ Φ₂ : RayField} {y y₁ y₂ : RayPoint}
variable {P₁ P₂ P₃ P₄ : Projection} {d₁ d₂ : RayPoint}

namespace LiftBounds

theorem change_eval (h : LiftBounds f C s v z₀ r R B) (hw : Weight f c C s A)
    (ha : BendTouch f C s K v ξ η) (ht : θ ∈ Icc 0 r) (d : Velocity) :
    |scoreChange f v z₀ θ d| ≤ 2*K*B*R^2*z₀.1*θ*‖d‖ := by
  have hK := ha.positive_level
  have hB := h.B_pos
  have hx := h.radius
  have hh := arc_control (J := fun t => scoreChange f v z₀ t d)
    (H := fun _ => B * (K * R^2 * (2*z₀.1) * ‖d‖)) ht.1
    (scoreChange_zero hw v z₀ d) continuousOn_const
  rw [arc_constant ht.1] at hh
  refine le_trans (hh ?_) (le_of_eq (by ring))
  intro u hu
  have hh := Icc_subset_Icc_right ht.2 hu
  have hu' := Icc_subset_Icc_right h.angle hh
  refine ⟨_,scoreChange_derivative hw _ _ _ hu',?_⟩
  rw [abs_mul,abs_of_pos (shift_positive hw _ _ _)]
  refine mul_le_mul (h.ratio _ hh) ((bend_eval ha.cap _ _ _).trans ?_) (abs_nonneg _) hB.le
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left (h.pathHeight _ hh) hK.le)
      (recoil_speed_le hx hu') (norm_nonneg _) (by positivity)) (norm_nonneg _)

theorem centered_eval (h : LiftBounds f C s v z₀ r R B) (hw : Weight f c C s A)
    (ha : BendTouch f C s K v ξ η) (ht : θ ∈ Icc 0 r) :
    |centeredShift f v z₀ θ| ≤ 4*K*B*R^2*z₀.1^2*θ^2 := by
  have hK := ha.positive_level
  have hB := h.B_pos
  have hx := h.radius
  have hh := arc_control (J := centeredShift f v z₀)
    (H := fun _ => 2*K*B*R^2*z₀.1*θ*(2*z₀.1)) ht.1
    (centered_zero hw _ _) continuousOn_const
  rw [arc_constant ht.1] at hh
  refine le_trans (hh ?_) (le_of_eq (by ring))
  intro u hu
  have hi := Icc_subset_Icc_right ht.2 hu
  have hj := Icc_subset_Icc_right h.angle hi
  refine ⟨_,centered_derivative hw _ _ hj,?_⟩
  have he : centeredSpeed f v z₀ u = scoreChange f v z₀ u (recoilSpeed z₀ u) := rfl
  rw [he]
  refine (h.change_eval hw ha hi _).trans ?_
  have ht' := ht.1
  exact mul_le_mul (mul_le_mul_of_nonneg_left hu.2 (by positivity))
    (recoil_speed_le hx hj) (norm_nonneg _) (by positivity)

end LiftBounds

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
