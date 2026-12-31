import FengWangKac.BoltzmannHSLxkDini

/-! # Projected distributions and their expected weak drifts -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Transport
open MeasureTheory
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type} {Ω : Type} [MeasurableSpace Ω]
variable {K L M T R C D ε η δ r s t u : ℝ} {y z v w : E}

variable {a : ℝ → H} {A : Coordinates H E}

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable {m : Measure E} [m.IsAddHaarMeasure]

variable {P : Game A} {q : Localizer m r}

/-- The random coordinates and drifts need only admit a common realization
at each fixed time. No measurable choice with respect to time is required. -/
structure Cloud (A : Coordinates H E) (Ω : Type) [MeasurableSpace Ω] (T C : ℝ) where
  μ : ℝ → Measure Ω
  prob : ∀ t, IsProbabilityMeasure (μ t)
  Y : ℝ → Ω → E
  B : ℝ → Ω → E
  hm : ∀ t, 0 ≤ t → Measurable (Y t)
  hb : ∀ t, 0 ≤ t → Integrable (B t) (μ t)
  lift : ∀ t ∈ Icc 0 T, ∃ c : Ω → ℝ, Integrable c (μ t) ∧ (∫ ω, c ω ∂μ t) ≤ C ∧
    ∀ᵐ ω ∂μ t, ∃ h, Y t ω = A.obs h ∧ B t ω = A.drift h ∧ A.cost h ≤ c ω

attribute [instance] Cloud.prob

variable (X : Cloud A Ω T C)

def Cloud.test (F : E → ℝ) (t : ℝ) := ∫ ω, F (X.Y t ω) ∂X.μ t

def Cloud.response (F : E → ℝ) (t : ℝ) :=
  ∫ ω, fderiv ℝ F (X.Y t ω) (X.B t ω) ∂X.μ t

/-- Cylinder continuity equation for an arbitrary fixed test. -/
structure Cloud.Evolves (F : E → ℝ) : Prop where
  derivative : ∀ t, 0 ≤ t → HasDerivWithinAt (X.test F) (X.response F t) (Ici 0) t
  continuous : ContinuousOn (X.response F) (Ici 0)

variable {F : E → ℝ}

omit [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem Cloud.obs_bound (ht : t ∈ Icc 0 T) (hR : ∀ h, ‖A.obs h‖ ≤ R) :
    ∀ᵐ ω ∂X.μ t, ‖X.Y t ω‖ ≤ R := by
  obtain ⟨_,_,_,hh⟩ := X.lift t ht
  filter_upwards [hh] with ω hω
  obtain ⟨h,he,_⟩ := hω
  rw [he]
  exact hR _

theorem Cloud.test_int (ht : t ∈ Icc 0 T) (hF : Continuous F) :
    Integrable (fun ω => F (X.Y t ω)) (X.μ t) := by
  obtain ⟨R,_,hr⟩ := A.bound
  obtain ⟨L,hL⟩ := (isCompact_closedBall (0:E) R).exists_bound_of_continuousOn hF.continuousOn
  refine (integrable_const L).mono' (hF.measurable.comp (X.hm t ht.1)).aestronglyMeasurable ?_
  filter_upwards [X.obs_bound ht hr] with ω hω
  exact hL _ (by simpa [Metric.mem_closedBall] using hω)

theorem Cloud.response_int (ht : t ∈ Icc 0 T) (hF : ContDiff ℝ 1 F) :
    Integrable (fun ω => fderiv ℝ F (X.Y t ω) (X.B t ω)) (X.μ t) := by
  obtain ⟨R,_,hr⟩ := A.bound
  have hc := hF.continuous_fderiv le_rfl
  obtain ⟨L,hL⟩ := (isCompact_closedBall (0:E) R).exists_bound_of_continuousOn hc.continuousOn
  refine ((X.hb t ht.1).norm.const_mul L).mono'
    ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (((hc.measurable.comp (X.hm t ht.1)).aestronglyMeasurable).prodMk
        (X.hb t ht.1).aestronglyMeasurable)) ?_
  filter_upwards [X.obs_bound ht hr] with ω hω
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    (hL _ (by simpa [Metric.mem_closedBall] using hω)) (norm_nonneg _))

end Transport
end FengWangKac.Boltzmann
