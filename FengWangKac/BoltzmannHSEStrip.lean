import FengWangKac.BoltzmannSphereBounds
import FengWangKac.BoltzmannSphereMoments

/-! # Finite hard-sphere evolutions with pointwise representatives -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann.HSE
open HardRelaxation

variable {u u' : ℝ → Velocity → ℝ} {f g : Velocity → ℝ}
variable {c C a A c' C' a' A' K E T S t r D δ : ℝ} {v w : Velocity}

/-- The lower Gaussian constants may depend on the length of the interval.
The equation holds for every velocity, including at the two time endpoints. -/
structure Strip (u : ℝ → Velocity → ℝ) (T C a E : ℝ) : Prop where
  time : 0 ≤ T
  upper_pos : 0 < C
  decay : 0 < a
  measurable : Measurable (Function.uncurry u)
  kinetic : ∀ t ∈ Icc 0 T, KineticBound (u t) E
  upper : ∀ t ∈ Icc 0 T, ∀ v, u t v ≤ bell C a v
  lower : ∃ c > 0, ∃ A > 0, ∀ t ∈ Icc 0 T, ∀ v, bell c A v ≤ u t v
  equation : ∀ t ∈ Icc 0 T, ∀ v, u t v = u 0 v +
    ∫ r in (0:ℝ)..t, Q sphereRate (u r) (u r) v

namespace Strip

theorem slice (hu : Strip u T C a E) (t : ℝ) : Measurable (u t) :=
  hu.measurable.comp (measurable_const.prodMk measurable_id)

theorem curve (hu : Strip u T C a E) : ∃ c A, GaussianCurve u T c C a A := by
  obtain ⟨c,hc,A,hA,hl⟩ := hu.lower
  have hb : ∀ t ∈ Icc 0 T, TwoGaussians (u t) c C a A :=
    fun t ht => ⟨hc,hu.upper_pos,hu.decay,hA,hl _ ht,hu.upper _ ht⟩
  exact ⟨c,A,hu.time,hu.measurable,fun t ht => ⟨(hb t ht).pos,(hu.kinetic _ ht).mass⟩,hb⟩

theorem solves (hu : Strip u T C a E) : SolvesCutoff sphereRate u T :=
  ae_of_all _ fun v _ ht => hu.equation _ ht v

theorem restrict (hu : Strip u T C a E) (ht : t ∈ Icc 0 T) : Strip u t C a E := by
  obtain ⟨c,hc,A,hA,hl⟩ := hu.lower
  have hh := Icc_subset_Icc (show (0:ℝ) ≤ 0 from le_rfl) ht.2
  exact ⟨ht.1,hu.upper_pos,hu.decay,hu.measurable,fun _ hr => hu.kinetic _ (hh hr),
    fun _ hr => hu.upper _ (hh hr),⟨c,hc,A,hA,fun _ hr => hl _ (hh hr)⟩,
    fun _ hr => hu.equation _ (hh hr)⟩

theorem conserved (hu : Strip u T C a E) (ht : t ∈ Icc 0 T) : SameMoments (u t) (u 0) := by
  obtain ⟨_,_,hg⟩ := (hu.restrict ht).curve
  exact moments_eq hg (hu.restrict ht).solves

theorem interval (hu : Strip u T C a E) (v : Velocity) :
    IntervalIntegrable (fun r => Q sphereRate (u r) (u r) v) volume 0 T := by
  obtain ⟨_,_,hg⟩ := hu.curve
  exact hg.hard_interval hardSphere_cutoff zero_lt_one le_rfl v

theorem continuous (hu : Strip u T C a E) (v : Velocity) :
    ContinuousOn (fun t => u t v) (Icc 0 T) := by
  have hc := intervalIntegral.continuousOn_primitive_interval' (hu.interval v) left_mem_uIcc
  rw [uIcc_of_le hu.time] at hc
  exact (continuousOn_const (c := u 0 v) |>.add hc).congr fun _ h => hu.equation _ h v

end Strip

end FengWangKac.Boltzmann.HSE
