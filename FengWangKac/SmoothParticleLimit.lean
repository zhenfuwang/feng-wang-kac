import FengWangKac.SmoothParticleLimitDemand
import FengWangKac.SmoothParticleEstimate
import FengWangKac.KacRoundBounds

/-!
# Removing the radial mollifier and the diagonal cutoff

The energy multiplier fixes one compact set for both approximations.
The limiting positive mass keeps the normalizations under control,
first along the diagonal cutoffs and then for each fixed cutoff along
all sufficiently fine mollifications.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology

namespace FengWangKac.SmoothParticle

variable {N : ℕ} {ψ : ℝ → ℝ} {K A : ℝ} {F : Configuration N → ℝ} {f : Velocity → ℝ}

private theorem product_support (χ u : Configuration N → ℝ)
    (hs : Function.support χ ⊆ lowEnergy K N) :
    Function.support (fun V => χ V * u V) ⊆ lowEnergy K N := by
  intro V hv
  exact hs (show χ V ≠ 0 from fun hz => hv (by simp [hz]))

private theorem product_range {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc 0 A) :
    x * y ∈ Icc 0 A := ⟨mul_nonneg hx.1 hy.1,(mul_le_of_le_one_left hy.1 hx.2).trans hy.2⟩

private theorem cutoff_support (hs : Function.support (ψ ∘ energy (N := N)) ⊆ lowEnergy K N)
    (m : ℕ) : Function.support (localEntropyWeight ψ m) ⊆ lowEnergy K N := by
  intro V hv
  exact hs (show ψ (energy V) ≠ 0 from fun hz => hv (by rw [localEntropyWeight_apply,hz,zero_mul]))

private theorem cutoff_limit (hc : ContDiff ℝ ∞ ψ) (hb : ∀ x, 0 ≤ x → ψ x ∈ Icc 0 1)
    (hs : Function.support (ψ ∘ energy (N := N)) ⊆ lowEnergy K N)
    (hi : Integrable F) (hu : ∀ᵐ V ∂volume, F V ∈ Icc 0 A) :
    BoundedLimit (lowEnergy K N) A (fun n V => localEntropyWeight ψ n V * F V)
      (fun V => (ψ ∘ energy) V * F V) := by
  refine ⟨fun n => product_support _ _ (cutoff_support hs n), product_support _ _ hs,
    fun n => (localEntropyWeight_smooth hc n).continuous.aemeasurable.mul hi.aemeasurable,
    Eventually.of_forall (fun n => hu.mono fun V hv => product_range
      (localEntropyWeight_range hb n V) hv),?_⟩
  filter_upwards [localEntropyWeight_ae_eq ψ] with V hv
  exact tendsto_const_nhds.congr' (hv.mono fun _ hn => congrArg (· * F V) hn.symm)

private theorem mollified_limit (hc : ContDiff ℝ ∞ ψ) (hb : ∀ x, 0 ≤ x → ψ x ∈ Icc 0 1)
    (hs : Function.support (ψ ∘ energy (N := N)) ⊆ lowEnergy K N)
    (hi : Integrable F) (hu : ∀ᵐ V ∂volume, F V ∈ Icc 0 A) (m : ℕ) :
    BoundedLimit (lowEnergy K N) A
      (fun n V => localEntropyWeight ψ m V * roundMollify n F V)
      (fun V => localEntropyWeight ψ m V * F V) := by
  have hsub := cutoff_support hs m
  refine ⟨fun _ => product_support _ _ hsub,product_support _ _ hsub,
    fun n => (localEntropyWeight_smooth hc m).continuous.aemeasurable.mul
      (roundMollify_integrable hi n).aemeasurable,?_,?_⟩
  · refine Eventually.of_forall fun n => ae_of_all _ fun V =>
      product_range (localEntropyWeight_range hb m V) ?_
    exact roundMollify_bounds hi (hu.mono fun _ hv _ => hv) n
  · exact (roundMollify_ae_tendsto hi.locallyIntegrable).mono fun V hv => hv.const_mul _

/-- Spatial limits at a fixed time with no regularity of the particle law
beyond integrability and the almost everywhere density bounds. -/
theorem demand_limits (C c R : ℝ) (hc : ContDiff ℝ ∞ ψ)
    (hb : ∀ x, 0 ≤ x → ψ x ∈ Icc 0 1)
    (hs : Function.support (ψ ∘ energy (N := N)) ⊆ lowEnergy K N)
    (hp : ∀ v, 0 < f v) (hf : Continuous f)
    (hl : IntegrableOn (logTestDensity f (fun _ => 1)) (lowEnergy K N))
    (hi : Integrable F) (hu : ∀ᵐ V ∂volume, F V ∈ Icc 0 A)
    (hm : 0 < mass (ψ ∘ energy) F) :
    Tendsto (fun m => demand f C c R (localEntropyWeight ψ m) F) atTop
      (𝓝 (demand f C c R (ψ ∘ energy) F)) ∧
    ∀ᶠ m in atTop, Tendsto
      (fun n => demand f C c R (localEntropyWeight ψ m) (roundMollify n F)) atTop
      (𝓝 (demand f C c R (localEntropyWeight ψ m) F)) ∧
    ∀ᶠ n in atTop, 0 < mass (localEntropyWeight ψ m) (roundMollify n F) := by
  have hK := lowEnergy_isCompact K N
  obtain ⟨ht,hpos⟩ := demand_tendsto C c R hK hp hf hl
    (χ := localEntropyWeight ψ) (g := fun _ => F) (cutoff_limit hc hb hs hi hu) hm
  refine ⟨ht,?_⟩
  filter_upwards [hpos] with m hm'
  exact demand_tendsto C c R hK hp hf hl (χ := fun _ => localEntropyWeight ψ m)
    (g := fun n => roundMollify n F) (mollified_limit hc hb hs hi hu m) hm'

end FengWangKac.SmoothParticle
