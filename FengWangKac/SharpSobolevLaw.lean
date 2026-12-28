import FengWangKac.SharpSobolevRepresentative
import FengWangKac.SharpSobolevData

/-! # Initial laws defined up to velocity null sets -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac.Sharp

variable {L J K T B t : ℝ} {n : ℕ} {f g : Velocity → ℝ}
variable {u b : ℝ → Velocity → ℝ}

/-- Distributional logarithmic derivatives and a Gaussian upper bound.
The local integrability states explicitly that the logarithm defines a
distribution. Point values on null sets do not enter the assumptions. -/
structure SobolevLaw (L J K : ℝ) (f : Velocity → ℝ) : Prop where
  pos : ∀ᵐ v ∂volume, 0 < f v
  mass : (∫ v, f v) = 1
  momentum : (∫ v, f v • v) = 0
  energy : (∫ v, ‖v‖^2 * f v) = 3
  gaussian : ∀ᵐ v ∂volume, f v ≤ L * exp (-‖v‖^2/L)
  locally : LocallyIntegrable (logDensity f) volume
  weak : ∃ a b, Sobolev.WeakLog J K (logDensity f) a b

theorem SobolevData.law (hi : SobolevData L J K f) (hc : Continuous f) :
    SobolevLaw L J K f :=
  ⟨ae_of_all _ hi.pos,hi.mass,hi.momentum,hi.energy,ae_of_all _ hi.gaussian,
    (hc.log fun v => (hi.pos v).ne').locallyIntegrable,hi.weak⟩

theorem SobolevLaw.representative (hi : SobolevLaw L J K f) (hJ : 0 ≤ J) :
    ∃ g, Continuous g ∧ g =ᵐ[volume] f ∧ SobolevData L J K g := by
  obtain ⟨a,b,h⟩ := hi.weak
  obtain ⟨u,hu,he,hw⟩ := h.representative hi.locally hJ
  let g := fun v => exp (u v)
  have hc : Continuous g := hu.rexp
  have hg : g =ᵐ[volume] f := by
    filter_upwards [he,hi.pos] with v hv hp
    exact (congrArg exp hv).trans (exp_log hp)
  have he' : logDensity g = u := funext fun v => log_exp (u v)
  refine ⟨g,hc,hg,fun v => exp_pos _,(integral_congr_ae hg).trans hi.mass,
    ?_,?_,?_,a,b,by rwa [he']⟩
  · exact (integral_congr_ae (hg.mono fun v hv => congrArg (· • v) hv)).trans hi.momentum
  · exact (integral_congr_ae (hg.mono fun v hv => congrArg (‖v‖^2 * ·) hv)).trans hi.energy
  · have hG : Continuous (fun v : Velocity => L * exp (-‖v‖^2/L)) := by fun_prop
    have hb : ∀ᵐ v ∂volume, g v ≤ L * exp (-‖v‖^2/L) := by
      filter_upwards [hi.gaussian,hg] with v hv hv' using hv'.trans_le hv
    intro v
    exact closure_minimal (Subset.rfl) (isClosed_le hc hG) (Measure.dense_of_ae hb v)

theorem tensorDensity_congr_ae (he : g =ᵐ[volume] f) :
    tensorDensity (N := n) g =ᵐ[volume] tensorDensity f := by
  have h : ∀ᵐ V : Configuration n ∂volume, ∀ i, g (V i) = f (V i) :=
    eventually_all.mpr fun i =>
      (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => (volume : Measure Velocity))
        (i := i)).eventually he
  filter_upwards [h] with V hV using Finset.prod_congr rfl fun i _ => hV i

end FengWangKac.Sharp
