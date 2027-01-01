import FengWangKac.BoltzmannPowerWeightQuartet

/-! # Coercivity in the two score channels after splitting off the common weight -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Fisher
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}
namespace PowerWeight
open Approximation
variable {seq seq' : ℕ → Velocity → ℝ}
variable {m : ℕ}
variable (j₀ : ℕ)
namespace Retained
open Weighted

/-- The first post-collisional weight in excess of the common shell weight. -/
def surplus (q : Pair) := weight j₀ q.1 - floorWeight j₀ q

theorem surplus_bounds (q : Pair) : 0 ≤ surplus j₀ q ∧ surplus j₀ q ≤ 2*margin j₀ q := by
  have ha := abs_le.mp (deviation j₀ q).1
  constructor
  · exact sub_nonneg.mpr (max_le (weight_pos j₀ _).le (by linarith only [ha]))
  unfold surplus floorWeight
  linarith only [ha,le_max_right (0:ℝ) (midpoint q^(j₀+1) - margin j₀ q)]

theorem other_nonneg (q : Pair) : 0 ≤ weight j₀ q.2 - floorWeight j₀ q := by
  have ha := abs_le.mp (deviation j₀ q).2
  exact sub_nonneg.mpr (max_le (weight_pos j₀ _).le (by linarith only [ha]))

/-- Retain both the common translation and the first single-particle channel.
The radial forcing is shifted inside the squares before estimating it. -/
theorem channels (q : Pair) (e : Direction) (v w : Velocity) (r t : ℝ) :
    -(meanWeight j₀ q/2)*(‖v‖^2+‖w‖^2+r^2) -
      skew j₀ q*(⟪(e:Velocity),v⟫_ℝ*r + ⟪cross e v,w⟫_ℝ) +
      2*t*(meanWeight j₀ q*r+skew j₀ q*⟪(e:Velocity),v⟫_ℝ) +
      floorWeight j₀ q/2 * ‖v‖^2 + surplus j₀ q/8 *
        (‖cross e v + w‖^2 + (⟪(e:Velocity),v⟫_ℝ + r)^2) ≤
      (2*meanWeight j₀ q + surplus j₀ q)*t^2 - floorWeight j₀ q/2 * ‖w‖^2 := by
  have hf := mul_nonneg (floor_nonneg j₀ q) (sq_nonneg (r-2*t))
  have hp := (surplus_bounds j₀ q).1
  have h₁ := mul_nonneg hp (sq_nonneg ‖cross e v + w‖)
  have h₂ := mul_nonneg hp (sq_nonneg (⟪(e:Velocity),v⟫_ℝ+r-4*t))
  have h₃ := mul_nonneg hp (sq_nonneg t)
  have h₄ := mul_nonneg (other_nonneg j₀ q) (add_nonneg (sq_nonneg ‖cross e v - w‖)
    (sq_nonneg (⟪(e:Velocity),v⟫_ℝ-r+2*t)))
  simp only [surplus,meanWeight,skew,norm_add_sq_real,norm_sub_sq_real,
    cross_norm_sq,unit_norm] at h₁ h₂ h₃ h₄ ⊢
  linarith only [hf,h₁,h₂,h₃,h₄]

end Retained
end PowerWeight
end Fisher
end FengWangKac.Boltzmann
