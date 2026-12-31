import FengWangKac.BoltzmannPowerWeightGeometry

/-! # A nonnegative common part and a positive semidefinite weight matrix -/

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
open Weighted
variable {X₀ Y₀ : ℝ}

def meanWeight (p : Pair) := (weight j₀ p.1 + weight j₀ p.2)/2
def skew (p : Pair) := (weight j₀ p.1 - weight j₀ p.2)/2
def floorWeight (p : Pair) := max 0 (midpoint p^(j₀+1) - margin j₀ p)

theorem mean_pos (p : Pair) : 0 < meanWeight j₀ p :=
  half_pos (add_pos (weight_pos j₀ _) (weight_pos j₀ _))

theorem floor_nonneg (p : Pair) : 0 ≤ floorWeight j₀ p := le_max_left _ _

theorem floor_outgoing (p : Pair) (σ : Direction) :
    floorWeight j₀ (outgoing p σ) = floorWeight j₀ p := by
  simp [floorWeight,midpoint,margin,allowance]

theorem deviation (p : Pair) :
    |weight j₀ p.1 - midpoint p^(j₀+1)| ≤ margin j₀ p ∧
    |weight j₀ p.2 - midpoint p^(j₀+1)| ≤ margin j₀ p := by
  have h₁ : linearEnergy p.1 - midpoint p = Weighted.contrast p / 2 := by
    unfold linearEnergy midpoint energy Weighted.contrast
    ring
  have h₂ : linearEnergy p.2 - midpoint p = -(Weighted.contrast p / 2) := by
    unfold linearEnergy midpoint energy Weighted.contrast
    ring
  have hc : |Weighted.contrast p/2| ≤ √(pairSize p) * speed p * 1 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [half_contrast p]
  constructor
  · rw [← mul_one (margin j₀ p)]
    apply shell_change j₀ (linearEnergy_pos _).le (midpoint_pos p).le (pairSize_left p)
      (midpoint_le p) _ zero_le_one
    rwa [h₁]
  rw [← mul_one (margin j₀ p)]
  apply shell_change j₀ (linearEnergy_pos _).le (midpoint_pos p).le (pairSize_right p)
    (midpoint_le p) _ zero_le_one
  rwa [h₂,abs_neg]

theorem skew_bound (p : Pair) : |skew j₀ p| ≤ margin j₀ p := by
  obtain ⟨h₁,h₂⟩ := deviation j₀ p
  rw [abs_le] at h₁ h₂
  rw [skew,abs_le]
  constructor <;> linarith only [h₁,h₂]

theorem matrix (p : Pair) :
    skew j₀ p^2 ≤ meanWeight j₀ p * (meanWeight j₀ p - floorWeight j₀ p) := by
  obtain ⟨h₁,h₂⟩ := deviation j₀ p
  have ha : floorWeight j₀ p ≤ weight j₀ p.1 :=
    max_le (weight_pos j₀ _).le (by linarith only [(abs_le.mp h₁).1])
  have hb : floorWeight j₀ p ≤ weight j₀ p.2 :=
    max_le (weight_pos j₀ _).le (by linarith only [(abs_le.mp h₂).1])
  rw [skew,meanWeight]
  linarith only [mul_le_mul_of_nonneg_right ha (weight_pos j₀ p.2).le,
    mul_le_mul_of_nonneg_right hb (weight_pos j₀ p.1).le]

theorem excess (p : Pair) :
    meanWeight j₀ p - floorWeight j₀ p ≤ 2 * margin j₀ p := by
  obtain ⟨h₁,h₂⟩ := deviation j₀ p
  rw [meanWeight,floorWeight]
  linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).2,
    le_max_right (0:ℝ) (midpoint p^(j₀+1) - margin j₀ p)]

end PowerWeight
end Fisher
end FengWangKac.Boltzmann
