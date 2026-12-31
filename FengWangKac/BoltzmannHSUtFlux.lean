import FengWangKac.BoltzmannHSUtContinuity
import FengWangKac.BoltzmannHSLrStrong

/-! # Strong continuity of the Boltzmann collision operator along viscosity limits -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.StrongLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P N G Z V σ d₀ p q τ₀ η₀ : ℝ}
variable {t Λ I : ℝ} {X₀ : Spin}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
open Fisher Fisher.Temporal
open Appendix.Regularized

theorem nested_sub {W : Rate} {F G : Event → ℝ} (hf : Integrable F W.law)
    (hg : Integrable G W.law) :
    nested W (F-G) =ᵐ[volume] nested W F - nested W G := by
  have hi : Integrable (fun x => W x * F x) events := W.pair.law_integrable.mp hf
  have hj : Integrable (fun x => W x * G x) events := W.pair.law_integrable.mp hg
  filter_upwards [hi.integral_prod_left.prod_right_ae,hj.integral_prod_left.prod_right_ae,
    Measure.ae_ae_of_ae_prod hi.prod_right_ae,Measure.ae_ae_of_ae_prod hj.prod_right_ae] with v hv hv' ha hb
  simp only [Pi.sub_apply,nested,mul_sub]
  rw [← integral_sub hv hv']
  refine integral_congr_ae ?_
  filter_upwards [ha,hb] with w hw hw'
  exact integral_sub hw hw'

theorem flux_le (hf : Integrable (difference f) (full b γ).law)
    (hg : Integrable (difference g) (full b γ).law) :
    velocityL1 (flux b γ f) (flux b γ g) ≤ gap b γ f g := by
  have hh := nested_l1 (hf.sub hg)
  simp only [Real.norm_eq_abs,Pi.sub_apply] at hh
  refine le_trans (le_of_eq ?_) hh
  apply integral_congr_ae
  filter_upwards [nested_sub hf hg] with v hv
  rw [hv,Pi.sub_apply]
  rfl

theorem flux_zero (h : S.Limit φ u) (ht : 0 ≤ t) :
    Tendsto (fun r => velocityL1 (flux b γ (u r)) (flux b γ (u t))) (𝓝[Ici 0] t) (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (gap_zero h ht)
    (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  refine le_trans (le_of_eq ?_) (flux_le (h.difference_integrable ht) (h.difference_integrable hr))
  apply integral_congr_ae
  exact ae_of_all _ fun _ => abs_sub_comm _ _

theorem flux_continuous (h : S.Limit φ u) :
    ContinuousOn (fun r => embed (flux b γ (u r))) (Ici 0) := by
  intro t ht
  rw [ContinuousWithinAt,tendsto_iff_dist_tendsto_zero]
  refine (flux_zero h ht).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (dist_embed (flux_integrable (h.difference_integrable hr))
    (flux_integrable (h.difference_integrable ht))).symm

end FengWangKac.Boltzmann.Continuation.Viscosity.StrongLimit
