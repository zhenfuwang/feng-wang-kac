import FengWangKac.BoltzmannRelaxationEstimate

/-! # A symmetric pointwise upper bound for the signed sixth moment increment -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Relaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}
variable {x₀ y₀ x₁ y₁ x₂ y₂ X₀ Y₀ G₁ K₂ a₀ b₀ d₀' δ₀ : ℝ} {i₁ j₁ : ℕ}
variable {seq : ℕ → Velocity → ℝ} {times : ℕ → ℝ}

def penalty (γ A R : ℝ) (p : Pair) :=
  budget A R (bracket p.1) (bracket p.2) (speed p ^ (γ+2))

theorem pair_bound (ht : Threshold γ A R) (ha : 0 ≤ A) (hγ : VerySoft γ)
    (p : Pair) (σ : Direction) :
    speed p ^ γ * gain p σ ≤ penalty γ A R p * width p σ := by
  unfold penalty
  rcases le_total (bracket p.2) (bracket p.1) with h | h
  · exact ordered ht ha hγ ⟨h,Or.inl ⟨rfl,rfl⟩⟩ σ
  rw [budget_swap]
  exact ordered ht ha hγ ⟨h,Or.inr ⟨rfl,rfl⟩⟩ σ

def bound (b : Angular) (γ A R : ℝ) (x : Event) :=
  (3/2:ℝ) * (penalty γ A R x.1 * secondWeight b (cosine x.1 x.2))

theorem full_bound (ht : Threshold γ A R) (ha : 0 ≤ A) (hγ : VerySoft γ)
    (b : Angular) (p : Pair) (σ : Direction) :
    full b γ (p,σ) * mirrorSum (pairSum sixth) p σ ≤ bound b γ A R (p,σ) := by
  have he : full b γ (p,σ) = speed p ^ γ * b (cosine p σ) := by
    by_cases hs : speed p = 0
    · have hn : γ ≠ 0 := by linarith only [hγ.2]
      simp [full,isotropic,hs,Real.zero_rpow hn]
    exact full_eq hs b γ σ
  rw [he,sixth_formula,bound]
  dsimp only [secondWeight]
  have hh := mul_le_mul_of_nonneg_right (pair_bound ht ha hγ p σ) (b.nonneg (cosine p σ))
  unfold width at hh
  linarith only [hh]

end Relaxation

end FengWangKac.Boltzmann
