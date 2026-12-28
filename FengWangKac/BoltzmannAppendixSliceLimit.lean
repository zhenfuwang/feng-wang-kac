import FengWangKac.BoltzmannAppendixLogLimit

/-! # Gaussian bounds, mass and weighted differences pass to pointwise limits -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ} {P : Velocity →L[ℝ] ℝ}

theorem bounds_limit (hs : ∀ n, TwoGaussians (seq n) c C a A)
    (ht : ∀ v, Tendsto (fun n => seq n v) atTop (𝓝 (f v))) : TwoGaussians f c C a A :=
  ⟨(hs 0).lower_pos,(hs 0).upper_pos,(hs 0).decay,(hs 0).exponent,
    fun v => ge_of_tendsto (ht v) (Eventually.of_forall fun n => (hs n).lower v),
    fun v => le_of_tendsto (ht v) (Eventually.of_forall fun n => (hs n).upper v)⟩

theorem log_limit (hs : ∀ n, LogSlice (seq n) c C a A L)
    (ht : ∀ v, Tendsto (fun n => seq n v) atTop (𝓝 (f v))) (v : Velocity) :
    Tendsto (fun n => logDensity (seq n) v) atTop (𝓝 (logDensity f v)) := by
  have hb := bounds_limit (fun n => (hs n).bounds) ht
  have hp : 0 < f v := (mul_pos hb.lower_pos (exp_pos _)).trans_le (hb.lower v)
  exact (ht v).log hp.ne'

theorem slice_limit (hs : ∀ n, LogSlice (seq n) c C a A L)
    (ht : ∀ v, Tendsto (fun n => seq n v) atTop (𝓝 (f v))) : LogSlice f c C a A L := by
  have hb := bounds_limit (fun n => (hs n).bounds) ht
  refine ⟨⟨fun v => (mul_pos hb.lower_pos (exp_pos _)).trans_le (hb.lower v),?_⟩,
    hb,control_limit (fun n => (hs n).logControl) (log_limit hs ht)⟩
  have hi : Integrable (bell C a) := (gaussian_integrable_velocity hb.decay).const_mul C
  have hh : Tendsto (fun n => ∫ v, seq n v) atTop (𝓝 (∫ v, f v)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n =>
      (hs n).continuous.aestronglyMeasurable) hi (fun n => ae_of_all _ fun v => ?_)
      (ae_of_all _ ht)
    exact (Real.norm_of_nonneg ((hs n).density.pos v).le).trans_le ((hs n).bounds.upper v)
  exact tendsto_nhds_unique hh (tendsto_const_nhds.congr'
    (Eventually.of_forall fun n => (hs n).density.mass.symm))

theorem slice_derivative_limit (hs : ∀ n, LogSlice (seq n) c C a A L)
    (ht : ∀ v, Tendsto (fun n => seq n v) atTop (𝓝 (f v))) (v : Velocity) :
    Tendsto (fun n => fderiv ℝ (seq n) v) atTop (𝓝 (fderiv ℝ f v)) := by
  have hf := slice_limit hs ht
  simp_rw [density_derivative hf.density.pos hf.logControl.diff,fun n =>
    density_derivative (hs n).density.pos (hs n).logControl.diff]
  exact (ht v).smul (score_limit (fun n => (hs n).logControl) (log_limit hs ht) v)

theorem slice_l1_limit (hs : ∀ n, LogSlice (seq n) c C a A L)
    (ht : ∀ v, Tendsto (fun n => seq n v) atTop (𝓝 (f v))) :
    Tendsto (fun n => velocityL1 (seq n) f) atTop (𝓝 0) := by
  have hf := slice_limit hs ht
  have hi : Integrable (bell C a) := (gaussian_integrable_velocity hf.bounds.decay).const_mul C
  have hh : Tendsto (fun n => ∫ v, |seq n v - f v|) atTop (𝓝 (∫ _ : Velocity, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n =>
      (((hs n).continuous.sub hf.continuous).abs.aestronglyMeasurable))
      (hi.add hf.density.integrable) (fun n => ae_of_all _ fun v => ?_) (ae_of_all _ fun v => ?_)
    · rw [Real.norm_eq_abs,abs_abs,Pi.add_apply]
      exact (abs_sub _ _).trans (add_le_add
        ((abs_of_pos ((hs n).density.pos v)).trans_le ((hs n).bounds.upper v))
        (abs_of_pos (hf.density.pos v)).le)
    simpa using ((ht v).sub_const (f v)).abs
  simpa only [velocityL1,integral_zero] using hh

end Appendix

end FengWangKac.Boltzmann
