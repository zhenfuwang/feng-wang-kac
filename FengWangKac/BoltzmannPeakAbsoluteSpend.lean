import FengWangKac.BoltzmannPeakAbsoluteLow

/-! # Vanishing spending near the zero set by dominated convergence -/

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

theorem spend (hc : ContinuousOn F (Ioi 0)) (hst : s ≤ t)
    (G : ℝ) (hb : ∀ r, 0 ≤ B₀ r) (hi : IntegrableOn B₀ (Ioc s t))
    (hz : ∀ r ∈ Ioc s t, B₀ r = 0 ∨ 0 < F r) (he : 0 < ε) :
    ∃ δ > (0:ℝ), δ + 2*G*(∫ r in s..t, low F B₀ δ r) < ε := by
  let d := fun n : ℕ => 1/((n:ℝ)+1)
  have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp : Tendsto (fun n => ∫ r in Ioc s t, low F B₀ (d n) r) atTop (𝓝 0) := by
    rw [← integral_zero (μ := volume.restrict (Ioc s t)) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence B₀
      (fun n => (low_int hc hi (d n)).aestronglyMeasurable) hi ?_ ?_
    · intro n
      exact ae_of_all _ fun r => (Real.norm_of_nonneg (low_nn hb F (d n) r)).trans_le
        (indicator_le_self' (fun _ _ => hb _) _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    refine tendsto_const_nhds.congr' ?_
    rcases hz r hr with h|h
    · apply Eventually.of_forall
      intro n
      simp [low,indicator,h]
    have hx : Tendsto (fun n => 2*d n) atTop (𝓝 0) := by simpa only [mul_zero] using hd.const_mul 2
    filter_upwards [hx.eventually (gt_mem_nhds h)] with n hn
    exact (indicator_of_notMem (show r ∉ Ioi 0 ∩ F ⁻¹' Iio (2*d n) from
      fun hh => hn.not_gt hh.2) _).symm
  have hv := hd.add (hp.const_mul (2*G))
  rw [mul_zero,add_zero] at hv
  obtain ⟨n,hn⟩ := (hv.eventually (gt_mem_nhds he)).exists
  exact ⟨d n,by unfold d; positivity,by rwa [intervalIntegral.integral_of_le hst]⟩

end SharpPeak.Physical.Variation
end FengWangKac.Boltzmann.Continuation.Partial
