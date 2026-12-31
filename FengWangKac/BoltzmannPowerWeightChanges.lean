import FengWangKac.BoltzmannPowerWeightMatrix

/-! # A full chord gain for changes of both weight coefficients -/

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

theorem variations (hc : center q₀ = center p) (hr : speed q₀ = speed p)
    (he : energy q₀ = energy p) :
    |skew j₀ q₀| ≤ margin j₀ p ∧
    |skew j₀ p - skew j₀ q₀| ≤ margin j₀ p * chord p q₀ ∧
    |meanWeight j₀ p - meanWeight j₀ q₀| ≤ margin j₀ p * chord p q₀ := by
  have hs : pairSize q₀ = pairSize p := by rw [pairSize,he,pairSize]
  have hd : 0 ≤ chord p q₀ := norm_nonneg _
  have hh : |(Weighted.contrast p - Weighted.contrast q₀)/2| ≤ √(pairSize p)*speed p*chord p q₀ := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [contrast_change hc hr]
  have hu := congrArg id he
  simp only [id_eq,energy] at hu
  have h₁ : |weight j₀ p.1 - weight j₀ q₀.1| ≤ margin j₀ p * chord p q₀ := by
    apply shell_change j₀ (linearEnergy_pos _).le (linearEnergy_pos _).le (pairSize_left p)
      ((pairSize_left q₀).trans_eq hs) _ hd
    rw [show linearEnergy p.1 - linearEnergy q₀.1 = (Weighted.contrast p - Weighted.contrast q₀)/2 by
      unfold linearEnergy Weighted.contrast; linarith only [hu]]
    exact hh
  have h₂ : |weight j₀ p.2 - weight j₀ q₀.2| ≤ margin j₀ p * chord p q₀ := by
    apply shell_change j₀ (linearEnergy_pos _).le (linearEnergy_pos _).le (pairSize_right p)
      ((pairSize_right q₀).trans_eq hs) _ hd
    rw [show linearEnergy p.2 - linearEnergy q₀.2 = -((Weighted.contrast p - Weighted.contrast q₀)/2) by
      unfold linearEnergy Weighted.contrast; linarith only [hu],abs_neg]
    exact hh
  refine ⟨(skew_bound j₀ q₀).trans_eq (by simp only [margin,allowance,hr,hs]),?_⟩
  rw [abs_le] at h₁ h₂
  simp only [meanWeight,skew,abs_le]
  constructor <;> constructor <;> linarith only [h₁,h₂]

end PowerWeight
end Fisher
end FengWangKac.Boltzmann
