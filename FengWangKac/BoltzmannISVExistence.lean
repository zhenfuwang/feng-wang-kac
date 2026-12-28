import FengWangKac.BoltzmannISVFolding
import FengWangKac.BoltzmannVerySoftInitialInverse

/-! # Application of the stated global existence and regularity input -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ISV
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

/-- The all-weights case of the existence and positive-time regularity input
from Imbert, Silvestre and Villani, Theorems 1.6, 2.1 and Section 10.
This does not supply any logarithmic bounds or Fisher monotonicity. -/
def Existence : Prop :=
  ∀ (b : Angular) (γ s Λ : ℝ), γ ∈ Ioc (-3:ℝ) 0 → s ∈ Ioo (0:ℝ) 1 →
    (∀ c, b (-c) = b c) → Comparable b (2*s) →
    0 ≤ Λ → Fisher.SphereGap b Λ →
    (∀ r > 0, r * |deriv (radial γ) r| / radial γ r ≤ 2 * √Λ) →
    ∀ f, PositiveDensity f → ContDiff ℝ 2 f → (∀ q > 0, Weighted f q) →
      ∃ u, u 0 = f ∧ GlobalClassical b γ u

theorem classical (hex : Existence) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : Criterion (unfolded b) γ ν₀ Λ) :
    ∃ u, u 0 = f ∧ GlobalClassical b γ u := by
  have hs : ν₀ / 2 ∈ Ioo (0:ℝ) 1 :=
    ⟨half_pos hb.exponent.1,by linarith only [hb.exponent.2]⟩
  have ha : Comparable (unfolded b) (2*(ν₀/2)) := by
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact hg.angular
  obtain ⟨u,hi,hu⟩ := hex _ γ _ Λ ⟨hγ.1,hγ.nonpos⟩ hs (unfolded_even b) ha hg.nonneg
    hg.gap (fun _ => hg.condition) f hf.density hf.smooth (fun q _ => weighted hf q)
  exact ⟨u,hi,global_fold hu hb.folded⟩

theorem initial_rate (hu : Regular b γ u) (hf : Datum (u 0) C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : TwoGaussians (u 0) c C a A) (ha : A < 2*a) (hT : 0 < T) :
    ∃ τ ∈ Ioc 0 T, ∃ R > 0, ∀ n, 2 ≤ n →
      FiniteRate (particles hf.slice hb.folded hγ n) u τ (R/n) := by
  obtain ⟨_,_,_,_,_,hq⟩ := hu T hT.le
  obtain ⟨τ,hτ,R,hR,hr⟩ := hq.initial_inverse hf hg hb hγ ha hT
  refine ⟨τ,hτ,R,hR,fun n hn => ?_⟩
  rw [particles,dif_pos hn,funext (hf.slice.datum.solution_independent hq.initial.datum
    hn hb.folded hγ.nonpos)]
  exact (hr n hn).2

end ISV

end FengWangKac.Boltzmann
