import FengWangKac.BoltzmannHSEwPotential

/-! # Angular limit of the weighted supporting functional -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Fisher.Weighted
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {c C a A L B K M R T r s t d δ ε τ γ l D ν₀ Λ α : ℝ}
variable {c' C' a' A' L' : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n k j : ℕ} {p : Pair} {σ : Direction}

variable {ψ : Velocity → ℝ} {m : ℕ}

theorem test_limit {kernels : ℕ → Angular}
    (hr : RateLimit b γ (fun n => full (kernels n) γ))
    (ht : SixthTest ψ K) (hf : LogSlice f c C a A L)
    (hb : b.Folded) (hc : ∀ n, (kernels n).Cutoff) (hγ : VerySoft γ) :
    Tendsto (fun n => ∫ v, ψ v * Q (full (kernels n) γ) f f v) atTop
      (𝓝 (∫ v, ψ v * softQ b γ f v)) := by
  simp_rw [← softQ_cutoff (hc _) hf.density hf.continuous]
  have hi := sixth_bell (half_pos (half_pos hf.bounds.decay)) (fluxConstant L C a b)
  have hm := hf.continuous.measurable
  refine tendsto_integral_of_dominated_convergence _ (fun n =>
    (ht.measurable.mul ((measurable_angularProjection hm _).mul hm)).aestronglyMeasurable)
    (hi.const_mul K) (fun n => ae_of_all _ fun v =>
      ht.majorant (flux_majorant hf hb hγ (hr.below n) v)) (ae_of_all _ fun v => ?_)
  have hh := hr.soft hb hγ (seq := fun _ => f) (fun _ => hf) (fun _ => tendsto_const_nhds) v
  simp_rw [Decay.collision_self _ _ hf.density] at hh
  exact hh.const_mul _

theorem WorkBound.production (hw : WorkBound b γ ν₀ K m) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ) :
    (∫ v, test f v * softQ b γ f v) ≤ charge K m f := by
  have he := fun n => (stepSize_range zero_lt_one n).1
  have hr := tilt_limit b (π/2) γ hb.exponent.1 he (stepSize_limit 1)
  have hc := fun n => hb.tilted_cutoff (he n)
  have ht := test_limit hr (test_bound hf) hf.slice hb.folded hc hγ
  by_contra! h
  obtain ⟨ε,hε,hε'⟩ := exists_between (sub_pos.mpr h)
  have hl : (∫ v, test f v * softQ b γ f v) ≤ charge K m f + ε := by
    apply le_of_tendsto ht
    filter_upwards [hw hf hb.exponent.1 ε hε] with n hn
    rw [test_cutoff hf (tilt_folded hb.folded hb.exponent.1 (he n) _) (hc n) hγ]
    exact hn
  linarith only [hl,hε']

end FengWangKac.Boltzmann.Fisher.Weighted
