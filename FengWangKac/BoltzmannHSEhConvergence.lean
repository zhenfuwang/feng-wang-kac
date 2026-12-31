import FengWangKac.BoltzmannHSEhCharge

/-! # Continuity of the integrated curvature charge under convergence of two jets -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Fisher.Hessian
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized

variable {a s K L R T Λ γ : ℝ} {g : Velocity → ℝ} {b : Angular}
variable {u : ℝ → Velocity → ℝ}
variable {p c C A : ℝ} {f : Velocity → ℝ} {v : Velocity}
variable {ι : Type*} {l : Filter ι} {U : ι → Velocity → ℝ}

private def squareForm (B : Covector) : Hess := B.smulRight B

private theorem square_continuous : Continuous squareForm :=
  (ContinuousLinearMap.smulRightL ℝ Velocity Covector).continuous.clm_apply continuous_id

private theorem curvature_formula (hf : Weight f c C a A) (v : Velocity) :
    curvature f v =
      -((f v)⁻¹ • fderiv ℝ (fderiv ℝ f) v - squareForm ((f v)⁻¹ • fderiv ℝ f v)) := by
  rw [curvature, ← hf.score, hf.slope_deriv]
  rfl

theorem curvature_tendsto (hf : Weight f c C a A)
    (hU : ∀ᶠ i in l, ∃ c' A', Weight (U i) c' C a A')
    (h₀ : Tendsto (fun i => U i v) l (𝓝 (f v)))
    (h₁ : Tendsto (fun i => fderiv ℝ (U i) v) l (𝓝 (fderiv ℝ f v)))
    (h₂ : Tendsto (fun i => fderiv ℝ (fderiv ℝ (U i)) v) l (𝓝 (fderiv ℝ (fderiv ℝ f) v))) :
    Tendsto (fun i => curvature (U i) v) l (𝓝 (curvature f v)) := by
  rw [curvature_formula hf]
  have hi := h₀.inv₀ (hf.pos v).ne'
  have hq := square_continuous.continuousAt.tendsto.comp (hi.smul h₁)
  refine ((hi.smul h₂).sub hq).neg.congr' ?_
  filter_upwards [hU] with i hi
  obtain ⟨c',A',h⟩ := hi
  exact (curvature_formula h v).symm

theorem total_tendsto_of_eventually [l.IsCountablyGenerated] (hp : p ∈ Icc (0:ℝ) 2)
    (hf : Weight f c C a A)
    (hU : ∀ᶠ i in l, ∃ c' A', LogSlice (U i) c' C a A' L ∧ ContDiff ℝ 2 (U i))
    (h₀ : ∀ v, Tendsto (fun i => U i v) l (𝓝 (f v)))
    (h₁ : ∀ v, Tendsto (fun i => fderiv ℝ (U i) v) l (𝓝 (fderiv ℝ f v)))
    (h₂ : ∀ v, Tendsto (fun i => fderiv ℝ (fderiv ℝ (U i)) v) l
      (𝓝 (fderiv ℝ (fderiv ℝ f) v))) :
    Tendsto (fun i => total p (U i)) l (𝓝 (total p f)) := by
  unfold total
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    ((Continuation.power_bell 2 hf.bounds.decay C).const_mul (3 * (2*L)^p)) ?_
  · filter_upwards [hU] with i hi
    obtain ⟨_,_,h,_⟩ := hi
    exact (charge_measurable h hp.1).aestronglyMeasurable
  · filter_upwards [hU] with i hi
    obtain ⟨_,_,h,_⟩ := hi
    exact ae_of_all _ (charge_bound h hp)
  refine ae_of_all _ fun v => (h₀ v).mul
    ((phi_continuous hp.1).continuousAt.tendsto.comp
      (curvature_tendsto hf ?_ (h₀ v) (h₁ v) (h₂ v)))
  filter_upwards [hU] with i hi
  obtain ⟨_,_,h,hs⟩ := hi
  exact ⟨_,_,h.bounds,hs⟩

theorem total_tendsto (hp : p ∈ Icc (0:ℝ) 2)
    {U : ℕ → Velocity → ℝ}
    (hf : LogSlice f c C a A L) (hs : ContDiff ℝ 2 f)
    (hu : ∀ n, LogSlice (U n) c C a A L) (hm : ∀ n, ContDiff ℝ 2 (U n))
    (h₀ : ∀ v, Tendsto (fun n => U n v) atTop (𝓝 (f v)))
    (h₁ : ∀ v, Tendsto (fun n => fderiv ℝ (U n) v) atTop (𝓝 (fderiv ℝ f v)))
    (h₂ : ∀ v, Tendsto (fun n => fderiv ℝ (fderiv ℝ (U n)) v) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ f) v))) :
    Tendsto (fun n => total p (U n)) atTop (𝓝 (total p f)) :=
  total_tendsto_of_eventually hp ⟨hf.bounds,hs⟩
    (Eventually.of_forall fun n => ⟨_,_,hu n,hm n⟩) h₀ h₁ h₂

end FengWangKac.Boltzmann.Fisher.Hessian
