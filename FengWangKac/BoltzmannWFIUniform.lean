import FengWangKac.BoltzmannWFIWork
import FengWangKac.BoltzmannHSEwCubic

/-! # Uniform weighted Fisher information and cubic integrals before stopping -/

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
namespace Weighted

/-- Under the sphere hypothesis, a finite horizon controls the weighted
Fisher information and the cubic integral with twelve powers of the
velocity bracket. No bound on the Gaussian or derivative constants of
the individual stopped solutions enters this conclusion. -/
theorem uniform (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) (hν : ν₀ < 1)
    (f : Velocity → ℝ) (T : ℝ) :
    ∃ B > (0:ℝ), ∀ ⦃τ c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      τ ≤ T → u 0 = f → LogSolution b γ u τ c C a A L →
      ∀ t ∈ Icc 0 τ, info (u t) ≤ B ∧
        Expected volume (fun v => bracket v^12 * u t v^3) B := by
  obtain ⟨K,_,m,hw⟩ := work_bound hγ hb hν hg hd
  obtain ⟨B,hB,he⟩ := hw.uniform hb hγ hg hd f T
  have h (v : Velocity) : bracket v^12 = weight v^3 := by
    rw [weight,show 12=2*2*3 by decide,pow_mul,pow_mul,bracket_sq]
  simp_rw [h]
  exact ⟨B,hB,he⟩

end Weighted
end Fisher
end FengWangKac.Boltzmann
