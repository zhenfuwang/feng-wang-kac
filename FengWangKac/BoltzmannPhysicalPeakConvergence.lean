import FengWangKac.BoltzmannPhysicalPeakInterval

/-! # Convergence of the damping integral on every compact regular time interval -/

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

theorem damping (H : Law γ ν₀ σ k) (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hst : s ≤ t) (he : Icc s t ⊆ smoothTimes u) :
    Tendsto (fun n => ∫ r in s..t, height (S.path (φ n) r)^(ν₀*k-σ*k))
      atTop (𝓝 (∫ r in s..t, height (version S φ r)^(ν₀*k-σ*k))) := by
  have hs : 0 ≤ s := (show 0 < s from (he (left_mem_Icc.mpr hst)).1).le
  obtain ⟨_,_,hi⟩ := upper_integral H hb S
  obtain ⟨c,hc,hf⟩ := floor S hb
  obtain ⟨M,_,hm⟩ := FullRange.compact H.small hb hl isCompact_Icc he 0 0
  have hv (n : ℕ) (r) (hr : r ∈ Icc s t) : height (S.path (φ n) r) ≤ M :=
    ciSup_le fun v => (le_abs_self _).trans ((hm n r hr).size.bound v)
  have hM := hc.trans_le ((hf (φ 0) s hs).trans (hv 0 s (left_mem_Icc.mpr hst)))
  let e := ν₀*k-σ*k
  simp_rw [intervalIntegral.integral_of_le hst]
  refine tendsto_integral_of_dominated_convergence (fun _ => c^e+M^e)
    (fun n => ((hi (φ n) s t hs hst).integrable.mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)).aestronglyMeasurable)
    (integrable_const _) ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have h₀ := hf (φ n) r (hs.trans hr.1.le)
    have hh := hc.trans_le h₀
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hh.le _)]
    rcases le_total 0 e with h|h
    · exact (Real.rpow_le_rpow hh.le (hv n r (Ioc_subset_Icc_self hr)) h).trans
        (le_add_of_nonneg_left (by positivity))
    exact (Real.rpow_le_rpow_of_nonpos hc h₀ h).trans (le_add_of_nonneg_right (by positivity))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have h₁ : r ∈ smoothTimes (version S φ) := by
    rw [FullRange.version_times H.small hb hl]
    exact he (Ioc_subset_Icc_self hr)
  have h₂ := SharpPeak.regular H.small hb hl h₁
  have h₃ := hc.trans_le (ge_of_tendsto' h₂ (fun n => hf (φ n) r (hs.trans hr.1.le)))
  exact h₂.rpow_const (Or.inl h₃.ne')

end SharpPeak.Physical
end FengWangKac.Boltzmann.Continuation.Partial
