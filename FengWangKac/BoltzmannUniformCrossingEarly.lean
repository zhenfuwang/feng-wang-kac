import FengWangKac.BoltzmannUniformCrossingInverse
import FengWangKac.BoltzmannUniformCrossingScalar

/-! # A common early bound across the critical line from integral data -/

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

open Fisher.PowerWeight Peaks

theorem early_separate (hb : PowerAngles b β ν₀ (π/2) l D) (h₀ : VerySoft γ₀)
    (hν : ν₀ < 1) (hI : 0 < I) :
    ∃ j : ℕ, ∀ J > (0:ℝ), ∀ N t₀ U : ℝ, 0 < t₀ → 0 < U → ∃ d > (0:ℝ), ∃ M > (0:ℝ),
    ∀ ⦃γ Λ T c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      γ ∈ Icc γ₀ (-2) → Fisher.SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
      LogSolution b γ u T c C a A L → T ≤ t₀ → γ+ν₀ < -2 →
      Fisher.information (u 0) ≤ I → info j (u 0) ≤ J → moment 2 (u 0) ≤ I → moment (2*(2*(j+1)+6)) (u 0) ≤ N →
      -2-d ≤ γ+ν₀ → (∀ v, u 0 v ≤ U) → ∀ v, u T v ≤ M := by
  obtain ⟨j,hj⟩ := inverse_separate hb h₀ hν hI
  refine ⟨j,fun J hJ N t₀ U ht₀ hU => ?_⟩
  obtain ⟨G,hG,hg⟩ := hj J hJ N t₀ ht₀
  obtain ⟨d,hd,M,hM,hm⟩ := scalar hU hG
  have hv := sub_pos.mpr hν
  refine ⟨d*(1-ν₀),by positivity,M,hM,?_⟩
  intro γ Λ T c C a A L u hγ hgap hsq hu ht hc hw hi he hn hδ hinit v
  have hp := order_pos hc hν
  have hp' : order γ ν₀ ≤ d := by
    rw [order,← div_eq_mul_inv,div_le_iff₀ hv]
    linarith only [hδ]
  have h₁ : height (u 0) ≤ U := ciSup_le hinit
  have hf := hu.slice T (right_mem_Icc.mpr hu.time)
  exact (dominates hf v).trans (hm _ ⟨hp,hp'⟩ _ (height_pos hf)
    ((Real.rpow_le_rpow_of_nonpos (height_pos hu.initial) h₁ (neg_nonpos.mpr hp.le)).trans
      (hg hγ hgap hsq hu ht hc hw hi he hn)))

theorem early (hb : PowerAngles b β ν₀ (π/2) l D) (h₀ : VerySoft γ₀)
    (hν : ν₀ < 1) (hI : 0 < I) :
    ∃ j : ℕ, ∀ N t₀ U : ℝ, 0 < t₀ → 0 < U → ∃ d > (0:ℝ), ∃ M > (0:ℝ),
    ∀ ⦃γ Λ T c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      γ ∈ Icc γ₀ (-2) → Fisher.SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
      LogSolution b γ u T c C a A L → T ≤ t₀ → γ+ν₀ < -2 →
      info j (u 0) ≤ I → moment 2 (u 0) ≤ I → moment (2*(2*(j+1)+6)) (u 0) ≤ N →
      -2-d ≤ γ+ν₀ → (∀ v, u 0 v ≤ U) → ∀ v, u T v ≤ M := by
  obtain ⟨j,hj⟩ := early_separate hb h₀ hν hI
  refine ⟨j,fun N t₀ U ht₀ hU => ?_⟩
  obtain ⟨d,hd,M,hM,h⟩ := hj I hI N t₀ U ht₀ hU
  refine ⟨d,hd,M,hM,?_⟩
  intro γ Λ T c C a A L u hγ hg hd hu ht hc hi
  exact h hγ hg hd hu ht hc ((information_le hu.initial j).trans hi) hi

end UniformCrossing
end FengWangKac.Boltzmann.Continuation.Partial
