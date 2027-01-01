import FengWangKac.BoltzmannPhysicalPeakCut

/-! # Recover the entire damping integral, even with a non-null singular time set -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
namespace SharpPeak.Physical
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

/-- No null-set assumption on the set of singular times is needed. -/
theorem exhaustive (ho : IsOpen E₀) (hs : s ≤ t) (hf : ContinuousOn F (Icc s t))
    (hn : ∀ r ∈ Icc s t, 0 ≤ F r) (hz : ∀ r ∈ Icc s t, r ∉ E₀ → F r = 0)
    (hG : 0 < G) (hi : IntervalIntegrable B₀ volume s t) (hb : ∀ r, 0 ≤ B₀ r)
    (hp : 0 < p) (hc : ContinuousOn Z₀ E₀) (hZ : ∀ r, 0 ≤ Z₀ r)
    (h : ∀ a b, s ≤ a → a ≤ b → b ≤ t → Icc a b ⊆ E₀ → Estimate F B₀ Z₀ p G a b)
    (h₀ : ∀ r, r ∉ E₀ → Z₀ r = 0) :
    IntervalIntegrable Z₀ volume s t ∧ Estimate F B₀ Z₀ p G s t := by
  obtain ⟨E,hc',he,hu,hm⟩ := ho.exists_iUnion_isClosed
  have ha : Expected (volume.restrict (Ioc s t)) Z₀
      ((F t + G*(∫ r in s..t, B₀ r) - F s)/p) := by
    refine expected_frequently (V := fun n => (E n).indicator Z₀)
      (fun n => (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).mp
        (cut_int hc (hc' n) (he n) hs))
      (fun n => ae_of_all _ fun _ => indicator_nonneg (fun _ _ => hZ _) _) ?_
      (Frequently.of_forall fun n => ?_)
    · exact ae_of_all _ fun r => by
        apply tendsto_const_nhds.congr'
        by_cases hr : r ∈ E₀
        · rw [← hu] at hr
          obtain ⟨i,hi⟩ := mem_iUnion.mp hr
          filter_upwards [eventually_ge_atTop i] with n hn
          exact (indicator_of_mem (hm hn hi) _).symm
        exact Eventually.of_forall fun n =>
          (h₀ r hr).trans (indicator_of_notMem (show r ∉ E n from fun hx => hr (he n hx)) _).symm
    · have hh := cut ho hs hf hn hz hG hi hb hp hc hZ h (hc' n) (he n)
      unfold Estimate at hh
      rw [intervalIntegral.integral_of_le hs] at hh
      rw [le_div_iff₀ hp]
      linarith only [hh]
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hs).mpr ha.integrable,?_⟩
  unfold Estimate
  rw [intervalIntegral.integral_of_le hs]
  linarith only [(le_div_iff₀ hp).mp ha.le]

end SharpPeak.Physical
end FengWangKac.Boltzmann.Continuation.Partial
