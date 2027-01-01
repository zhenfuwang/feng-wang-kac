import FengWangKac.BoltzmannPhysicalPeakZero

/-! # Extending the one-sided estimate up to and across a closed zero set -/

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

theorem passage (ho : IsOpen E₀) (hs : s ≤ t) (hf : ContinuousOn F (Icc s t))
    (hn : ∀ r ∈ Icc s t, 0 ≤ F r) (hz : ∀ r ∈ Icc s t, r ∉ E₀ → F r = 0)
    (hG : 0 < G) (hi : IntervalIntegrable B₀ volume s t) (hb : ∀ r, 0 ≤ B₀ r)
    (h : ∀ r ∈ Icc s t, Icc s r ⊆ E₀ → F s ≤ F r + G*(∫ a in s..r, B₀ a)) :
    F s ≤ F t + G*(∫ a in s..t, B₀ a) := by
  by_cases he : Icc s t ⊆ E₀
  · exact h t (right_mem_Icc.mpr hs) he
  have hj : IsCompact (Icc s t ∩ E₀ᶜ) := isCompact_Icc.inter_right ho.isClosed_compl
  obtain ⟨x,hx,hm⟩ := hj.exists_isLeast (not_subset.mp he |>.imp fun _ h => h)
  have h₁ : F s ≤ F x + G*(∫ a in s..x, B₀ a) := by
    rcases hx.1.1.eq_or_lt with h₀|h₀
    · simp [h₀]
    have h₂ := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
    rw [uIcc_of_le hs] at h₂
    have he' : IsClosed {r | r ∈ Icc s t ∧ F s ≤ F r + G*(∫ a in s..r, B₀ a)} :=
      isClosed_Icc.isClosed_le continuousOn_const (hf.add (continuousOn_const.mul h₂))
    have hl : Ico s x ⊆ {r | r ∈ Icc s t ∧ F s ≤ F r + G*(∫ a in s..r, B₀ a)} := by
      intro r hr
      have hv := hr.2.trans_le hx.1.2
      refine ⟨⟨hr.1,hv.le⟩,h r ⟨hr.1,hv.le⟩ ?_⟩
      intro y hy
      exact by_contra fun h' => (hy.2.trans_lt hr.2).not_ge (hm ⟨⟨hy.1,hy.2.trans hv.le⟩,h'⟩)
    have hv := closure_minimal hl he'
    rw [closure_Ico h₀.ne] at hv
    exact (hv (right_mem_Icc.mpr h₀.le)).2
  refine h₁.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ hG.le))
  · rw [hz x hx.1 hx.2]
    exact hn _ (right_mem_Icc.mpr hs)
  rw [intervalIntegral.integral_of_le hx.1.1,intervalIntegral.integral_of_le hs]
  exact setIntegral_mono_set (intervalIntegrable_iff_integrableOn_Ioc_of_le hs |>.mp hi)
    (ae_of_all _ hb) (Eventually.of_forall fun _ h => ⟨h.1,h.2.trans hx.1.2⟩)

end SharpPeak.Physical
end FengWangKac.Boltzmann.Continuation.Partial
