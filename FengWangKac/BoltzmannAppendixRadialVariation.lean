import FengWangKac.BoltzmannAppendixRowPath

/-! # Bounds for the two mixed radial terms, the curvature term and the second radial term -/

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

theorem mixed (h : LiftBounds f C s v z₀ r R B) (hw : Weight f c C s A)
    (ha : BendTouch f C s K v ξ η) (hγ : VerySoft γ) (ht : θ ∈ Ioc 0 r) :
    |radialOne γ z₀ ξ * liftedRemainder f v η z₀ θ| ≤
      K * (6 * arcIntegral (rowCharge f C s K B R v ξ η z₀) θ + 12*B*R^2*θ^2) := by
  have hK := ha.positive_level
  have hB := h.B_pos
  have hx := h.radius
  have hh : FoldAngle θ := Ioc_subset_Ioc_right h.angle ht
  have ht' := ht.1
  have hi := Ioc_subset_Icc_self ht
  have hm := (h.change_eval hw ha hi (rotation z₀ θ η)).trans
    (mul_le_mul_of_nonneg_left (rotation_bound z₀ hh ha.right) (by positivity))
  rw [abs_mul,liftedRemainder]
  refine (mul_le_mul (radialOne_le hγ hx ha.left)
    ((abs_add_le _ _).trans (add_le_add (h.row_primitive hw ha hi) hm))
    (abs_nonneg _) (by positivity)).trans_eq ?_
  field_simp
  ring

theorem drift (h : LiftBounds f C s v z₀ r R B) (hw : Weight f c C s A)
    (ha : BendTouch f C s K v ξ η) (ht : θ ∈ Ioc 0 r) :
    |scoreChange f v z₀ θ (liftDrift z₀ θ ξ η)| ≤ K * (8*B*R^2*θ^2) := by
  have hK := ha.positive_level
  have hB := h.B_pos
  have hx := h.radius
  have hh : FoldAngle θ := Ioc_subset_Ioc_right h.angle ht
  have ht' := ht.1
  refine (h.change_eval hw ha (Ioc_subset_Icc_self ht) _).trans ?_
  refine (mul_le_mul_of_nonneg_left (drift_bound hx hh ha.left ha.right) (by positivity)).trans_eq ?_
  field_simp
  ring

theorem radial (h : LiftBounds f C s v z₀ r R B) (hw : Weight f c C s A)
    (ha : BendTouch f C s K v ξ η) (hγ : VerySoft γ) (ht : θ ∈ Ioc 0 r) :
    |radialTwo γ z₀ ξ η * centeredShift f v z₀ θ| ≤ K * (72*B*R^2*θ^2) := by
  have hx := h.radius
  rw [abs_mul]
  refine (mul_le_mul (radialTwo_le hγ _ ha.left ha.right)
    (h.centered_eval hw ha (Ioc_subset_Icc_self ht)) (abs_nonneg _) (by positivity)).trans_eq ?_
  field_simp
  ring

end LiftBounds

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
