import FengWangKac.BoltzmannUniformCrossingThreshold
import FengWangKac.BoltzmannHSLlGlobal

/-! # A common terminal height for arbitrarily long stopped solutions -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
namespace UniformCrossing
open Fisher.LocalCap
open Viscosity
variable {I J W E U₀ H₀ D₀ R₀ t t₀ t₁ α₀ p₀ q₀ γ₃ Λ : ℝ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f} {i m₀ : ℕ}
variable {χ₀ s₀ C₀ A₀ γ₄ γ₅ d₁ e₁ N₀ N₁ V₀ L₀ M₀ I₀ G₀ J₀ : ℝ}
variable {m₁ m₂ m₃ j₀ j₁ : ℕ}

/-- The onset time and height are independent of the initial supremum,
Gaussian constants and pointwise bounds on logarithmic derivatives. -/
theorem late (H : Balance γ₀ ν₀ σ k) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hτ : 0 < τ) (w : Velocity) (I : ℝ) :
    ∃ n : ℕ, ∀ N : ℝ, ∃ t₀ > (0:ℝ), ∃ M > (0:ℝ),
    ∀ ⦃γ Λ T c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      γ ∈ Icc γ₀ (-2) → Fisher.SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
      LogSolution b γ u T c C a A L → Fisher.information (u 0) ≤ I →
      moment 2 (u 0) ≤ I → moment (2*(n+6)) (u 0) ≤ N →
      SameMoments (u 0) (thermal τ w) → t₀ ≤ T → ∀ v, u T v < M := by
  obtain ⟨i,hi⟩ := common_slice H hb I
  obtain ⟨j,hj⟩ := threshold hb H.soft hτ I
  refine ⟨i+j+4,fun N => ?_⟩
  obtain ⟨X,_,hx⟩ := hi N
  obtain ⟨M,hM,η,hη,hm⟩ := hj X N
  obtain ⟨s,hs,hr⟩ := uniform_relaxation hb H.soft hτ w I N hη
  refine ⟨s+1,by positivity,M,hM,?_⟩
  intro γ Λ T c C a A L u hγ hg hd hu hf he hp hw ht
  have hN {n} (hn : n ≤ i+j+4) := reduce hu.initial hn hp
  obtain ⟨r,hR,hu'⟩ := hx hγ hg hd hu hf he (hN (by omega)) s hs.le ht
  have hR' : r ∈ Icc 0 T := ⟨hs.le.trans hR.1.le,hR.2⟩
  have hv := hr hγ hg hd (restrict_solution hu hR') hf (hN (by omega)) hw hR.1.le
  exact hm hγ hg hd hu hf (hN (by omega)) hR' hu' hv.le T (right_mem_Icc.mpr hR.2)

end UniformCrossing
end FengWangKac.Boltzmann.Continuation.Partial
