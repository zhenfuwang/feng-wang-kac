import FengWangKac.RelaxationTail
import FengWangKac.FluxRewriteScore

/-!
# Entropy under changing Gaussian references

A single energy moment controls the difference of the logarithms of
two product references. In particular, this applies to laws supported
in a fixed energy sublevel. The estimates require no continuity of the
densities and even allow convergence off a null set in velocity space.
-/

noncomputable section
open MeasureTheory Real Filter
open scoped Topology

namespace FengWangKac

variable {N : ℕ} {K l L l' L' : ℝ} {f : Velocity → ℝ} {g : ℕ → Velocity → ℝ}
  {F : Configuration N → ℝ}

/-- The logarithm of a product reference grows at most linearly in the energy. -/
theorem GaussianProfile.abs_log_tensor_le (h : GaussianProfile l L f)
    (hl : 0 < l) (hL : 0 < L) :
    ∀ᵐ V : Configuration N ∂volume,
      |log (tensorDensity f V)| ≤ logProfileBound l L * energy V := by
  have hi : ∀ᵐ V : Configuration N ∂volume, ∀ i,
      |log (f (V i))| ≤ logProfileBound l L * bracket (V i) ^ 2 :=
    eventually_all.mpr fun i =>
      (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin N => (volume : Measure Velocity))
        (i := i)).eventually (h.abs_log_le hl hL)
  filter_upwards [hi] with V hv
  rw [tensorDensity,log_prod _ _ (fun i _ => (h.pos (V i)).ne'),energy,Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hv i)

private theorem reference_majorant {w : Velocity → ℝ}
    (hF : EntropyPair F (tensorDensity f))
    (hl : 0 < l) (hL : 0 < L) (hl' : 0 < l') (hL' : 0 < L')
    (hf : GaussianProfile l L f) (hw : GaussianProfile l' L' w) :
    ∀ᵐ V ∂volume, ‖entropyDensity F (tensorDensity w) V‖ ≤
      ‖entropyDensity F (tensorDensity f) V‖ +
        (logProfileBound l L + logProfileBound l' L') * (energy V * F V) := by
  filter_upwards [hF.nonneg,hf.abs_log_tensor_le (N := N) hl hL,
    hw.abs_log_tensor_le (N := N) hl' hL'] with V hv hx hy
  have he : entropyDensity F (tensorDensity w) V = entropyDensity F (tensorDensity f) V +
      (log (tensorDensity f V) - log (tensorDensity w V)) * F V := by
    by_cases hz : F V = 0
    · simp [entropyDensity,hz]
    rw [entropyDensity,entropyDensity,log_div hz (tensorDensity_pos hw.pos V).ne',
      log_div hz (tensorDensity_pos hf.pos V).ne']
    ring
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hv,← mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add hx hy)) hv

/-- Finite energy suffices for changing the Gaussian reference. -/
theorem EntropyPair.reference_tendsto_ae_of_energy (hF : EntropyPair F (tensorDensity f))
    (he : Integrable (fun V => energy V * F V))
    (hl : 0 < l) (hL : 0 < L) (hl' : 0 < l') (hL' : 0 < L')
    (hf : GaussianProfile l L f) (hg : ∀ n, GaussianProfile l' L' (g n))
    (hlim : ∀ᵐ v ∂volume, Tendsto (fun n => g n v) atTop (𝓝 (f v))) :
    (∀ n, EntropyPair F (tensorDensity (g n))) ∧
      Tendsto (fun n => normalizedEntropy F (tensorDensity (g n))) atTop
        (𝓝 (normalizedEntropy F (tensorDensity f))) := by
  have hb := hF.integrable.norm.add
    (he.const_mul (logProfileBound l L + logProfileBound l' L'))
  have hm (n : ℕ) : AEStronglyMeasurable (entropyDensity F (tensorDensity (g n))) volume := by
    have hx := hF.integrable_left.aemeasurable
    have hy := (tensorDensity_integrable (N := N) (hg n).integrable).aemeasurable
    exact (hx.mul (hx.div hy).log).aestronglyMeasurable
  have hu (n : ℕ) := reference_majorant hF hl hL hl' hL' hf (hg n)
  refine ⟨fun n => ⟨hF.nonneg,ae_of_all _ (tensorDensity_pos (hg n).pos),hF.mass,
    tensorDensity_mass_one (hg n).mass,hb.mono' (hm n) (hu n)⟩,?_⟩
  unfold normalizedEntropy
  apply Tendsto.const_mul
  refine tendsto_integral_of_dominated_convergence _ hm hb hu ?_
  have hh : ∀ᵐ V : Configuration N ∂volume, ∀ i,
      Tendsto (fun n => g n (V i)) atTop (𝓝 (f (V i))) :=
    eventually_all.mpr fun i =>
      (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin N => (volume : Measure Velocity))
        (i := i)).eventually hlim
  filter_upwards [hh] with V hv
  have hp : Tendsto (fun n => tensorDensity (g n) V) atTop (𝓝 (tensorDensity f V)) :=
    tendsto_finset_prod _ fun i _ => hv i
  by_cases hz : F V = 0
  · simp [entropyDensity,hz]
  have hpos := (tensorDensity_pos hf.pos V).ne'
  exact ((tendsto_const_nhds.div hp hpos).log (div_ne_zero hz hpos)).const_mul (F V)

theorem EntropyPair.reference_tendsto_of_energy (hF : EntropyPair F (tensorDensity f))
    (he : Integrable (fun V => energy V * F V))
    (hl : 0 < l) (hL : 0 < L) (hl' : 0 < l') (hL' : 0 < L')
    (hf : GaussianProfile l L f) (hg : ∀ n, GaussianProfile l' L' (g n))
    (hlim : ∀ v, Tendsto (fun n => g n v) atTop (𝓝 (f v))) :
    (∀ n, EntropyPair F (tensorDensity (g n))) ∧
      Tendsto (fun n => normalizedEntropy F (tensorDensity (g n))) atTop
        (𝓝 (normalizedEntropy F (tensorDensity f))) :=
  hF.reference_tendsto_ae_of_energy he hl hL hl' hL' hf hg (ae_of_all _ hlim)

/-- For a low-energy law, the energy hypothesis follows from support. -/
theorem EntropyPair.reference_tendsto (hF : EntropyPair F (tensorDensity f))
    (hs : Function.support F ⊆ lowEnergy K N)
    (hl : 0 < l) (hL : 0 < L) (hl' : 0 < l') (hL' : 0 < L')
    (hf : GaussianProfile l L f) (hg : ∀ n, GaussianProfile l' L' (g n))
    (hlim : ∀ v, Tendsto (fun n => g n v) atTop (𝓝 (f v))) :
    (∀ n, EntropyPair F (tensorDensity (g n))) ∧
      Tendsto (fun n => normalizedEntropy F (tensorDensity (g n))) atTop
        (𝓝 (normalizedEntropy F (tensorDensity f))) :=
  hF.reference_tendsto_of_energy (integrable_mul_lowEnergy hF.integrable_left hs continuous_energy)
    hl hL hl' hL' hf hg hlim

end FengWangKac
