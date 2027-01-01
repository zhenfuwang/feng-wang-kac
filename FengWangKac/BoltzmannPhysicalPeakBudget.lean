import FengWangKac.BoltzmannPhysicalPeakContinuity
import FengWangKac.BoltzmannUniformScoreJoint

/-! # A locally integrable peak coefficient computed on the limit itself -/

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

/-- The coefficient vanishes off the regular set. It charges no mass to singular times. -/
def cost (i : ℕ) (ν₀ : ℝ) (S : Scheme b γ f) (φ : ℕ → ℕ)
    (u : ℝ → Velocity → ℝ) :=
  (smoothTimes u).indicator (fun t => 1+coeff S φ i (2+ν₀) t)

theorem cost_meas (H : Law γ ν₀ σ k) (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) (i : ℕ) :
    Measurable (cost i ν₀ S φ u) := by
  classical
  exact ContinuousOn.measurable_piecewise (continuousOn_const.add (continuous H hl hb i))
    continuous_zero.continuousOn (FullRange.regular_open hb hl).measurableSet

theorem cost_nonneg (hl : S.Limit φ u) (i : ℕ) (ν₀ t : ℝ) :
    0 ≤ cost i ν₀ S φ u t := by
  by_cases ht : t ∈ smoothTimes u
  · rw [cost,indicator_of_mem ht]
    exact add_nonneg zero_le_one (nonnegative (version_density hl (show 0 < t from ht.1).le) _ _)
  rw [cost,indicator_of_notMem ht]

theorem budget (H : Law γ ν₀ σ k) (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) (i : ℕ) :
    ∃ K > (0:ℝ), ∀ s t, 0 ≤ s → s ≤ t →
      Expected (volume.restrict (Ioc s t)) (cost i ν₀ S φ u) (K*(1+(t-s))) := by
  obtain ⟨K,hK,F,_,hf,hi,hh⟩ := UniformScore.joint i (version_limit hl) hb H.small
  refine ⟨1+K,by positivity,fun s t hs hst => ?_⟩
  have h₁ : Expected (volume.restrict (Ioc s t)) (fun _ => 1) (t-s) := by
    refine ⟨integrable_const _,?_⟩
    rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le hst,mul_one]
  have h₂ := h₁.add (hi s t hs hst)
  refine (h₂.trans (show t-s+K*(1+(t-s)) ≤ (1+K)*(1+(t-s)) by linarith)).mono_ae
    (cost_meas H hl hb i) (ae_of_all _ (cost_nonneg hl i ν₀)) ?_
  have hu : Ioc s t ⊆ Ioi 0 := fun _ h => hs.trans_lt h.1
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hu hh] with r hr
  by_cases hm : r ∈ smoothTimes u
  · rw [cost,indicator_of_mem hm]
    exact add_le_add le_rfl (ciSup_le fun v => (hr v).2.le)
  rw [cost,indicator_of_notMem hm]
  exact add_nonneg zero_le_one (hf r).le

end SharpPeak.Physical
end FengWangKac.Boltzmann.Continuation.Partial
