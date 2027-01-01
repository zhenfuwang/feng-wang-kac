import FengWangKac.BoltzmannSharpPeakBudget

/-! # The missing endpoint for time integrability on the viscosity limit -/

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
open Fisher.LocalCap Nested.Endpoint.Polynomial
open Viscosity
variable {I J W E U₀ H₀ D₀ R₀ t t₀ t₁ α₀ p₀ q₀ γ₃ Λ : ℝ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f} {i m₀ : ℕ}
open Peaks Smoothing
open Appendix.Regularized hiding height
variable {F B₀ : ℝ → ℝ}

theorem balanced (H : Balance γ ν₀ σ k) : Law γ ν₀ σ k :=
  ⟨H.soft,H.sum,H.angle.1,H.positive,H.scale⟩

theorem endpoint (H : Balance γ ν₀ σ k) (hb : PowerAngles b β ν₀ (π/2) l D)
    (h : S.Limit φ u) :
    ∃ R > (0:ℝ), ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      Expected (volume.restrict (Icc s t))
        (fun r => height (version S φ r)^((ν₀-σ)/(1-σ))) (R*(1+(t-s))) := by
  have ha : (ν₀-σ)/(1-σ) = ν₀*k-σ*k := by
    rw [div_eq_iff (by linarith [H.gap,H.angle.2] : 1-σ ≠ 0),← sub_mul,mul_assoc,
      mul_comm k,H.scale,mul_one]
  rw [ha]
  obtain ⟨R,hR,hr⟩ := upper_integral (balanced H) hb S
  refine ⟨R,hR,fun s t hs hst =>
    expected_frequently (V := fun n r => height (S.path (φ n) r)^(ν₀*k-σ*k))
      (fun n => (hr (φ n) s t hs hst).integrable) ?_ ?_
      (Frequently.of_forall fun n => (hr (φ n) s t hs hst).le)⟩
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hrt
    obtain ⟨_,_,_,_,_,hf⟩ := S.slice (φ n) (hs.trans hrt.1)
    exact Real.rpow_nonneg (height_pos hf).le _
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left hs)
    (ae_regular H hb (version_limit h) t)] with r ht
  exact (approach H hb h ht).rpow_const (Or.inr (sub_nonneg.mpr H.ratio.le))

theorem endpoint_budget (H : Balance γ ν₀ σ k) (hb : PowerAngles b β ν₀ (π/2) l D)
    (h : S.Limit φ u) (hT : 0 ≤ T) : PowerBudget u ((ν₀-σ)/(1-σ)) T := by
  obtain ⟨_,_,hr⟩ := endpoint H hb h
  refine ⟨fun t => height (version S φ t)^((ν₀-σ)/(1-σ)),?_,?_⟩
  · rw [intervalIntegrable_iff,uIoc_of_le hT]
    exact IntegrableOn.mono_set (hr 0 T le_rfl hT).integrable Ioc_subset_Icc_self
  filter_upwards [ae_regular H hb (version_limit h) T] with t ht
  have ht' := (show 0 < t from ht.1).le
  filter_upwards [version_eq h ht'] with v hv
  exact Real.rpow_le_rpow ((h.density _ ht').nonneg v)
    (hv.symm.trans_le (at_regular (smooth_version H hb h) ht v))
    (div_nonneg (sub_nonneg.mpr H.gap.le) (sub_nonneg.mpr (H.gap.trans H.angle.2).le))

end SharpPeak
end FengWangKac.Boltzmann.Continuation.Partial
