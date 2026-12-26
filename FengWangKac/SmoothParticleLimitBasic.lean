import FengWangKac.SmoothParticleDemand
import FengWangKac.BoundedLogGenerator

/-!
# Passing to the limit in bounded particle densities

The common support is compact. Almost everywhere convergence and an
eventual uniform bound therefore suffice for integration against every
locally integrable test on that support. Normalization preserves these
properties whenever the limiting mass is positive.
-/

noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology

namespace FengWangKac.SmoothParticle

variable {N : ℕ}

structure BoundedLimit (S : Set (Configuration N)) (A : ℝ)
    (g : ℕ → Configuration N → ℝ) (u : Configuration N → ℝ) : Prop where
  support : ∀ n, Function.support (g n) ⊆ S
  support_limit : Function.support u ⊆ S
  measurable : ∀ n, AEMeasurable (g n) volume
  bound : ∀ᶠ n in atTop, ∀ᵐ V ∂volume, g n V ∈ Icc 0 A
  converges : ∀ᵐ V ∂volume, Tendsto (fun n => g n V) atTop (𝓝 (u V))

namespace BoundedLimit

variable {S : Set (Configuration N)} {A : ℝ}
  {g : ℕ → Configuration N → ℝ} {u : Configuration N → ℝ}

/-- Convergence of the integrals against a fixed integrable coefficient. -/
theorem weighted (h : BoundedLimit S A g u)
    {H : Configuration N → ℝ} (hi : IntegrableOn H S) :
    Tendsto (fun n => ∫ V, H V * g n V) atTop (𝓝 (∫ V, H V * u V)) := by
  have he (q : Configuration N → ℝ) (hs : Function.support q ⊆ S) :
      (∫ V, H V * q V) = ∫ V in S, H V * q V := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
    intro V hv
    rw [show q V = 0 from by_contra fun hq => hv (hs hq),mul_zero]
  simp_rw [he u h.support_limit,fun n => he (g n) (h.support n)]
  have hH : Integrable H (volume.restrict S) := hi
  refine tendsto_integral_filter_of_dominated_convergence (fun V => ‖H V‖ * A)
    (Eventually.of_forall fun n =>
      hH.aestronglyMeasurable.mul (h.measurable n).restrict.aestronglyMeasurable)
    ?_ (hH.norm.mul_const A) ?_
  · filter_upwards [h.bound] with n hn
    filter_upwards [ae_restrict_of_ae hn] with V hv
    rw [norm_mul,Real.norm_of_nonneg hv.1]
    exact mul_le_mul_of_nonneg_left hv.2 (norm_nonneg _)
  · filter_upwards [ae_restrict_of_ae h.converges] with V hv
    exact hv.const_mul _

theorem mass_tendsto (h : BoundedLimit S A g u) (hS : IsCompact S) :
    Tendsto (fun n => ∫ V, g n V) atTop (𝓝 (∫ V, u V)) := by
  simpa only [one_mul] using h.weighted (H := fun _ => 1)
    (integrableOn_const hS.measure_ne_top)

theorem normalized (h : BoundedLimit S A g u) (hS : IsCompact S)
    (hm : 0 < ∫ V, u V) :
    BoundedLimit S (|A| / ((∫ V, u V) / 2))
      (fun n V => g n V / ∫ W, g n W) (fun V => u V / ∫ W, u W) := by
  have ht := h.mass_tendsto hS
  constructor
  · intro n V hv
    exact h.support n (show g n V ≠ 0 from fun hz => hv (by simp [hz]))
  · intro V hv
    exact h.support_limit (show u V ≠ 0 from fun hz => hv (by simp [hz]))
  · exact fun n => (h.measurable n).div_const _
  · filter_upwards [h.bound, ht.eventually (lt_mem_nhds (half_lt_self hm))] with n hn hp
    filter_upwards [hn] with V hv
    exact ⟨div_nonneg hv.1 ((half_pos hm).trans hp).le, div_le_div₀
      (abs_nonneg _) (hv.2.trans (le_abs_self A)) (half_pos hm) hp.le⟩
  · filter_upwards [h.converges] with V hv
    exact hv.div ht hm.ne'

theorem logTest_tendsto (h : BoundedLimit S A g u)
    {f : Velocity → ℝ} (hl : IntegrableOn (logTestDensity f (fun _ => 1)) S) :
    Tendsto (fun n => ∫ V, logTestDensity f (g n) V) atTop (𝓝 (∫ V, logTestDensity f u V)) := by
  have he (q : Configuration N → ℝ) : logTestDensity f q =
      fun V => logTestDensity f (fun _ => 1) V * q V := funext (logTestDensity_mul f q)
  simp_rw [he u,fun n => he (g n)]
  exact h.weighted hl

end BoundedLimit
end FengWangKac.SmoothParticle
