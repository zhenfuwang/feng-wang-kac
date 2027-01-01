import FengWangKac.BoltzmannPeakAbsoluteCriterion
import FengWangKac.BoltzmannPeakAbsoluteUpper

/-! # Absolute continuity of the sharp reciprocal height throughout positive time -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
namespace SharpPeak.Physical.Variation
open Fisher.LocalCap Nested.Endpoint.Polynomial
open Viscosity
variable {I J W E U₀ H₀ D₀ R₀ t t₀ t₁ α₀ p₀ q₀ γ₃ Λ : ℝ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f} {i m₀ : ℕ}
open Peaks Smoothing
open Appendix.Regularized hiding height
variable {F B₀ : ℝ → ℝ}
open Appendix.ClassicalUpgrade Appendix.ClassicalUpgrade.HigherOrder
open Appendix.ClassicalUpgrade.HigherOrder.Spacetime
variable {Z₀ Z₁ : ℝ → ℝ} {E₀ : Set ℝ} {a₀ a₁ a₂ d₁ V₀ A₀ : ℝ}
variable {ξ : Velocity} {m₁ : ℕ}
variable {E₁ : Set ℝ} {E₂ : ℕ → Set ℝ}
open scoped Interval NNReal
variable {I₀ : ℕ → ℝ × ℝ} {J₀ : Finset ℕ} {F₀ : ℝ → ℝ}
variable {X₀ : Set (ℝ × ℝ)} {x₀ y₀ : ℝ}

/-- Absolute continuity on every compact interval of positive times, with the value zero
at singular times. The proof uses the physical budget without a singular-time defect. -/
theorem absolute_power (H : Law γ ν₀ σ k) (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) (hs : 0 < s) (hst : s ≤ t) :
    AbsolutelyContinuousOnInterval (reciprocal (version S φ) (σ*k)) s t := by
  obtain ⟨i,G,hG,hg⟩ := comparison H hl hb
  obtain ⟨K,hK,hb'⟩ := budget H hl hb i
  refine absolute (continuous_power H hl hb H.p_pos) hs hst hG (cost_nonneg hl i ν₀)
    (hb' s t hs.le hst).integrable ?_ (nn H hl hb hs _) ?_
    (fun _ hδ => upper H hl hb hs H.p_pos hδ t)
  · intro a b ha hab _
    have hn := intervalIntegral.integral_nonneg (μ := volume) hab
      (fun r _ => cooling_nn H hl hb (ν₀*k-σ*k) r)
    exact (le_add_of_nonneg_right (mul_nonneg (half_pos H.p_pos).le hn)).trans
      (hg a b (hs.trans_le ha) hab).2
  intro r _
  by_cases hr : r ∈ smoothTimes u
  · exact Or.inr (Real.rpow_pos_of_pos (on_regular H hl hb hr).1 _)
  exact Or.inl (indicator_of_notMem hr _)

end SharpPeak.Physical.Variation
end FengWangKac.Boltzmann.Continuation.Partial
