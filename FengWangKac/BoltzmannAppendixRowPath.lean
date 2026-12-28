import FengWangKac.BoltzmannAppendixLiftVariation

/-! # Pathwise control of the score remainder by the same directional Hessian deficit -/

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

theorem row_change (h : LiftBounds f C s v z₀ r R B) (hw : Weight f c C s A)
    (ha : BendTouch f C s K v ξ η) (ht : θ ∈ Icc 0 r) (d : Velocity) :
    |shiftRatio f v z₀ θ * bend f (raised v z₀ θ) d η - bend f v d η| ≤
      K * rowCharge f C s K B R v ξ η z₀ θ * ‖d‖ := by
  have hK := ha.positive_level
  have hp := shift_positive hw v z₀ θ
  have hi : |⟪ξ,d⟫_ℝ| ≤ ‖d‖ := (abs_real_inner_le_norm _ _).trans_eq (by rw [ha.left,one_mul])
  have hx := h.radius
  have hh := h.positive
  have hb := h.B_pos
  have ht' := ht.1
  let z := raised v z₀ θ
  let p := shiftRatio f v z₀ θ
  have he : p * bend f z d η - bend f v d η =
      p * (bend f z d η - K * height C s f z * ⟪ξ,d⟫_ℝ) +
      K * (p*height C s f z - height C s f v) * ⟪ξ,d⟫_ℝ := by rw [ha.left_exact];ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos hK,abs_of_pos hp]
  have hj := mul_le_mul (mul_le_mul_of_nonneg_left (h.height_change hw ht) hK.le)
    hi (abs_nonneg _) (by positivity)
  refine (add_le_add (mul_le_mul_of_nonneg_left (ha.left_row z d) hp.le) hj).trans_eq ?_
  unfold rowCharge
  dsimp only [z,p]
  ring

theorem row_primitive (h : LiftBounds f C s v z₀ r R B) (hw : Weight f c C s A)
    (ha : BendTouch f C s K v ξ η) (ht : θ ∈ Icc 0 r) :
    |scoreRemainder f v η z₀ θ| ≤
      2*K*z₀.1 * arcIntegral (rowCharge f C s K B R v ξ η z₀) θ := by
  have hK := ha.positive_level
  have hx := h.radius
  have hi := rowCharge_continuous hw K B R v ξ η z₀ (ht.2.trans h.angle)
  have h' := arc_control ht.1 (scoreRemainder_zero hw v η z₀)
    ((continuousOn_const (c := 2*K*z₀.1)).mul hi)
  rw [arcIntegral,integral_const_mul] at h'
  apply h'
  intro t hh
  have ht' := Icc_subset_Icc_right ht.2 hh
  have hu := Icc_subset_Icc_right h.angle ht'
  refine ⟨_,scoreRemainder_derivative hw v η z₀ hu,(h.row_change hw ha ht' _).trans ?_⟩
  have hn := rowCharge_nonneg h hw K ξ η hh.1
  exact (mul_le_mul_of_nonneg_left (recoil_speed_le hx hu)
    (mul_nonneg hK.le hn)).trans_eq (by ring)

theorem path_nonneg (h : LiftBounds f C s v z₀ r R B) (hw : Weight f c C s A)
    (K : ℝ) (ξ η : Velocity) (θ : ℝ) : 0 ≤ arcIntegral (rowCharge f C s K B R v ξ η z₀) θ :=
  integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioc).mono fun _ ht =>
    rowCharge_nonneg h hw K ξ η ht.1.le)

end LiftBounds

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
