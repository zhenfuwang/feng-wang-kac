import FengWangKac.BoltzmannSharpGapTail

/-! # Extracting the cost of an interval from the integrable excess -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
namespace SharpPeak
namespace Gaps
open Fisher.LocalCap Nested.Endpoint.Polynomial
open Viscosity
variable {I J W E U₀ H₀ D₀ R₀ t t₀ t₁ α₀ p₀ q₀ γ₃ Λ : ℝ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f} {i m₀ : ℕ}
open Peaks Smoothing
open Appendix.Regularized hiding height
variable {F B₀ : ℝ → ℝ}
variable {E₀ : Set ℝ} {U₁ U₂ V₁ : ℝ → ℝ} {F₀ : Finset ℝ} {a₀ a₁ a₂ b₀ b₁ X₀ : ℝ}

variable {Y₀ : ℝ → ℝ}

/-- β here is the ratio of the height integrability exponent to the inverse exponent. -/
theorem point_cost {β : ℝ} (hβ : 0 < β) (hθ : θ*β = 1-θ)
    (ha : 0 < a) (hr : 0 < r) (hy : 0 < y) (he : a*y ≤ r^θ) :
    a^β*r^(θ-1) ≤ y^(-β) := by
  have hh := Real.rpow_le_rpow_of_nonpos hy ((le_div_iff₀' ha).mpr he) (neg_nonpos.mpr hβ.le)
  rw [Real.div_rpow (by positivity) ha.le,← Real.rpow_mul hr.le,Real.rpow_neg ha.le,
    div_inv_eq_mul,mul_comm,show θ*(-β) = θ-1 by linarith only [hθ]] at hh
  exact hh

theorem extract {β : ℝ} (hβ : 0 < β) (hθ : θ*β = 1-θ)
    (ha : 0 < a) (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T)
    (hi : IntegrableOn (fun r => Y₀ r^(-β)) (Icc 0 T))
    (hy : ∀ᵐ r ∂volume.restrict (Icc 0 T), 0 < Y₀ r)
    (hN : 2*N ≤ a^β*(t-s)^(θ-1)) (he : ∀ r ∈ Ioc s t, a*Y₀ r ≤ (t-s)^θ) :
    (t-s)^θ ≤ 2/a^β * (∫ r in s..t, excess (fun z => Y₀ z^(-β)) N r) := by
  have hr := sub_pos.mpr hst
  let X := a^β*(t-s)^(θ-1)
  have hx : (∫ _r in s..t, X/2) ≤ ∫ r in s..t, excess (fun z => Y₀ z^(-β)) N r := by
    rw [intervalIntegral.integral_of_le hst.le,intervalIntegral.integral_of_le hst.le]
    have hh : Ioc s t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc hs ht)
    refine integral_mono_ae (integrableOn_const
      ((measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne)
      ((excess_int hi N).mono_set hh) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae_restrict_of_subset hh hy]
      with r h₁ h₂
    refine le_trans ?_ (le_max_left _ _)
    unfold X
    linarith only [hN,point_cost hβ hθ ha hr h₂ (he r h₁)]
  rw [intervalIntegral.integral_const,smul_eq_mul] at hx
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2/a^β))
  unfold X
  rw [Real.rpow_sub hr,Real.rpow_one]
  field_simp

end Gaps
end SharpPeak
end FengWangKac.Boltzmann.Continuation.Partial
