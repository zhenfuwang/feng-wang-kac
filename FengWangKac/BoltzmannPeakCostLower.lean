import FengWangKac.BoltzmannPeakCostThreshold

/-! # Physical potential required in every interval preceding a singular time -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
namespace SharpPeak.Physical.Exposure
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

/-- A constant and a polynomial weight work simultaneously at every singular time. -/
theorem lower (H : Balance γ ν₀ σ k) (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) :
    ∃ i : ℕ, ∃ c > (0:ℝ), ∀ t ∈ singular u, ∀ s : ℝ, 0 < s → s < t →
      c*(t-s)^(σ/ν₀) ≤ ∫ r in s..t, cost i ν₀ S φ u r := by
  have H₀ := balanced H
  obtain ⟨i,G,hG,hg⟩ := comparison H₀ hl hb
  obtain ⟨_,_,hi⟩ := budget H₀ hl hb i
  have hp := H₀.p_pos
  refine ⟨i,min 1 (σ*k/2)/G,div_pos (lt_min zero_lt_one (half_pos hp)) hG,fun t ht s hs hst => ?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ hG,mul_comm _ G,
    show σ/ν₀ = σ*k/(ν₀*k) by rw [mul_div_mul_right _ _ H.exponent.ne']]
  have hz := singular_zero H₀ hl hb ht hp
  obtain ⟨hd,hl'⟩ := hg s t hs hst.le
  rw [hz,zero_add] at hl'
  refine threshold (F := fun r => height (version S φ r)) hp H.ratio hst hd ?_
    ((le_add_of_nonneg_left (nn H₀ hl hb hs _)).trans hl')
  have h₁ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hst.le).mpr
    (hi _ _ hs.le hst.le).integrable
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left hs.le) (ae_regular H hb hl t)]
      with r hr hr'
  refine ⟨(on_regular H₀ hl hb hr').1,?_,indicator_of_mem hr' _⟩
  have hm := (hg r t (hs.trans_le hr.1) hr.2).2
  rw [hz,zero_add] at hm
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (half_pos hp).le
    (intervalIntegral.integral_nonneg hr.2 fun a _ => cooling_nn H₀ hl hb _ a)))
    (hm.trans (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval hr.1 hr.2 le_rfl
      (ae_of_all _ (cost_nonneg hl i ν₀)) h₁) hG.le))

end SharpPeak.Physical.Exposure
end FengWangKac.Boltzmann.Continuation.Partial
