import FengWangKac.BoltzmannContinuationPowers

/-! # Convex averaging of the two incoming energies on a collision sphere -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}

def average (c x y : ℝ) := (1+c)/2*x + (1-c)/2*y

theorem average_power (n : ℕ) (hx : 0 ≤ X) (hy : 0 ≤ Y) (hc : |c| ≤ 1) :
    average c X Y ^ n + average c Y X ^ n ≤ X^n + Y^n := by
  have hp : 0 ≤ (1+c)/2 := by linarith only [(abs_le.mp hc).1]
  have hq : 0 ≤ (1-c)/2 := by linarith only [(abs_le.mp hc).2]
  have he : (1+c)/2 + (1-c)/2 = 1 := by ring
  have h₁ := (convexOn_pow (𝕜 := ℝ) n).2 (mem_Ici.mpr hx) (mem_Ici.mpr hy) hp hq he
  have h₂ := (convexOn_pow (𝕜 := ℝ) n).2 (mem_Ici.mpr hy) (mem_Ici.mpr hx) hp hq he
  simp only [smul_eq_mul] at h₁ h₂
  unfold average
  linarith only [h₁,h₂]

theorem two_powers (n : ℕ) (hx : 0 ≤ X) (hy : 0 ≤ Y) (hc : |c| ≤ 1)
    (h₁ : average c X Y + d ∈ Icc 0 R) (h₂ : average c X Y - d ∈ Icc 0 R)
    (h₃ : average c Y X - d ∈ Icc 0 R) (h₄ : average c Y X + d ∈ Icc 0 R) :
    (average c X Y + d)^(n+2) + (average c Y X - d)^(n+2) - (X^(n+2) + Y^(n+2)) +
      ((average c X Y - d)^(n+2) + (average c Y X + d)^(n+2) - (X^(n+2) + Y^(n+2))) ≤
      2 * curvature n * R^n * d^2 := by
  linarith only [reflected_power n h₁ h₂,reflected_power n h₄ h₃,average_power (n+2) hx hy hc]

def power (n : ℕ) (v : Velocity) := bracket v^(2*n)

theorem power_eq (n : ℕ) (v : Velocity) : power n v = linearEnergy v^n := by
  rw [power,pow_mul,bracket_sq]
  rfl

theorem split_pair (ht : total p₁ = total p₀) (he : imbalance p₁ = c*imbalance p₀ + d) :
    linearEnergy p₁.1 = average c (linearEnergy p₀.1) (linearEnergy p₀.2) + d/2 ∧
    linearEnergy p₁.2 = average c (linearEnergy p₀.2) (linearEnergy p₀.1) - d/2 := by
  rw [Relaxation.difference,Relaxation.difference] at he
  unfold average linearEnergy
  simp only [Relaxation.total,bracket_sq] at ht he
  constructor <;> linarith only [ht,he]

theorem within_total (ht : total p₁ = total p₀) :
    linearEnergy p₁.1 ∈ Icc 0 (total p₀) ∧ linearEnergy p₁.2 ∈ Icc 0 (total p₀) := by
  rw [← ht,Relaxation.total,bracket_sq,bracket_sq]
  exact ⟨⟨(linearEnergy_pos _).le,le_add_of_nonneg_right (by positivity)⟩,
    ⟨(linearEnergy_pos _).le,le_add_of_nonneg_left (by positivity)⟩⟩

end Continuation

end FengWangKac.Boltzmann
