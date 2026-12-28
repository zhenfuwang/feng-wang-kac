import FengWangKac.BoltzmannAppendixAngularBudget

/-! # Kinematic bounds at a fixed velocity, radius, frame and scattering angle -/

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
variable {V₁ V₂ V₃ X₀ : Velocity} {F₀ F₁ F₂ : Frame} {x₁ x₂ : Spin} {r₁ r₂ α₁ α₂ N : ℝ}
variable {a₁ a₂ b₁ b₂ : Velocity} {𝒜 𝒝 : Bilinear} {𝒢 ℋ : Covector}

/-- A collision sampled at fixed relative speed and scattering angle. -/
structure Site (v : Velocity) (x : Spin) (θ : ℝ) : Prop where
  radius : 0 < x.1
  angle : FoldAngle θ

def post (v : Velocity) (x : Spin) (θ : ℝ) := v + kick θ x
def other (v : Velocity) (x : Spin) (θ : ℝ) := partner v x - kick θ x

variable {z₀ : Spin}

theorem Site.distance (h : Site v z₀ θ) :
    ‖v - partner v z₀‖ = z₀.1 := by rw [partner,sub_sub_cancel,spoke_norm,abs_of_pos h.radius]

theorem Site.after_distance (h : Site v z₀ θ) :
    ‖post v z₀ θ - other v z₀ θ‖ = z₀.1 := by
  have he : post v z₀ θ - other v z₀ θ = spoke z₀ θ := by
    unfold post other partner kick
    module
  rw [he,spoke_norm,abs_of_pos h.radius]

theorem Site.shift (h : Site v z₀ θ) : ‖kick θ z₀‖ ≤ θ*z₀.1 := by
  have he := h.angle.kick_le z₀
  rw [abs_of_pos h.radius] at he
  exact he.trans (mul_le_mul_of_nonneg_right (Real.sin_le h.angle.1.le) h.radius.le)

theorem Site.energy (h : Site v z₀ θ) :
    bracket (post v z₀ θ)^2 + bracket (other v z₀ θ)^2 =
      bracket v^2 + bracket (partner v z₀)^2 := by
  have he := energy_outgoing (v,(draw v θ z₀).1) (draw v θ z₀).2
  rw [draw_outgoing v θ h.radius,draw_partner] at he
  simp only [Boltzmann.energy] at he
  simp only [bracket_sq,post,other]
  linarith only [he]

def spanSize (v : Velocity) (x : Spin) := bracket v + bracket (partner v x)

theorem span_pos (v : Velocity) (x : Spin) : 0 < spanSize v x :=
  add_pos (bracket_pos _) (bracket_pos _)

theorem Site.speed (h : Site v z₀ θ) : z₀.1 ≤ spanSize v z₀ := by
  rw [← h.distance]
  exact (norm_sub_le _ _).trans (add_le_add (norm_le_bracket _) (norm_le_bracket _))

theorem Site.squares (h : Site v z₀ θ) :
    bracket (post v z₀ θ)^2 + bracket (other v z₀ θ)^2 ≤ spanSize v z₀ ^ 2 := by
  rw [h.energy,spanSize]
  linarith only [mul_pos (bracket_pos v) (bracket_pos (partner v z₀))]

theorem Site.post_le (h : Site v z₀ θ) : bracket (post v z₀ θ) ≤ spanSize v z₀ :=
  le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans h.squares) (span_pos _ _).le

theorem Site.other_le (h : Site v z₀ θ) : bracket (other v z₀ θ) ≤ spanSize v z₀ :=
  le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans h.squares) (span_pos _ _).le

theorem Site.partner_le (h : Site v z₀ θ) :
    bracket (partner v z₀) ≤ θ * spanSize v z₀ + bracket (other v z₀ θ) := by
  refine (bracket_le_dist_add _ (other v z₀ θ)).trans (add_le_add_right ?_ _)
  rw [other,sub_sub_cancel]
  exact h.shift.trans (mul_le_mul_of_nonneg_left h.speed h.angle.1.le)

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
