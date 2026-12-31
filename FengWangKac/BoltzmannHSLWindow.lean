import FengWangKac.BoltzmannHSLCompare

/-! # Time windows for almost-everywhere hard-sphere evolutions -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HSL

variable {v w x y z p h d v₀ y₀ x₀ : Velocity} {e σ : Direction} {f g ψ : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {A B C D E K L M R T a b c m r s t δ ε ρ τ η : ℝ}


open HardRelaxation LongTime

/-- The estimates require neither a lower bound nor a continuous representative.
The null set for the upper bound may vary with time. -/
structure Window (u : ℝ → Velocity → ℝ) (T C a E : ℝ) : Prop where
  time : 0 ≤ T
  upper_pos : 0 < C
  decay : 0 < a
  measurable : Measurable (Function.uncurry u)
  kinetic : ∀ t ∈ Icc 0 T, KineticBound (u t) E
  upper : ∀ t ∈ Icc 0 T, u t ≤ᵐ[volume] bell C a
  equation : SolvesCutoff sphereRate u T

theorem window_of_strip (hu : HSE.Strip u T C a E) : Window u T C a E :=
  ⟨hu.time,hu.upper_pos,hu.decay,hu.measurable,hu.kinetic,fun _ ht => ae_of_all _
    (hu.upper _ ht),hu.solves⟩

namespace Window

theorem slice (hu : Window u T C a E) (t : ℝ) : Measurable (u t) :=
  hu.measurable.comp (measurable_const.prodMk measurable_id)

theorem nonneg (hu : Window u T C a E) (ht : t ∈ Icc 0 T) (v : Velocity) : 0 ≤ u t v :=
  (hu.kinetic t ht).nonneg v

theorem interval (hu : Window u T C a E) :
    ∀ᵐ v : Velocity, IntervalIntegrable (fun r => Q sphereRate (u r) (u r) v) volume 0 T := by
  let J := Function.uncurry fun t => Q sphereRate (u t) (u t)
  let L := fun v => 2 * HSE.budget C a * linearEnergy v * bell C a v
  have hm : Measurable J := measurable_Q _ hu.measurable
  have hl : Measurable L := by unfold L linearEnergy bell; fun_prop
  have hs : MeasurableSet {p : ℝ × Velocity | |J p| ≤ L p.2} :=
    measurableSet_le hm.abs (hl.comp measurable_snd)
  have hj : ∀ᵐ v : Velocity, ∀ᵐ t ∂volume.restrict (Icc 0 T), |J (t,v)| ≤ L v := by
    apply (Measure.ae_ae_comm hs).mp
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    obtain ⟨f,hf,_,he⟩ := clip_band (hu.kinetic t ht) (hu.slice t) hu.decay
      hu.upper_pos (hu.upper t ht)
    filter_upwards [Q_congr sphereRate he] with v hv
    exact (congrArg abs hv.symm).le.trans (hf.collision v)
  filter_upwards [hj] with v hv
  have hi : IntegrableOn (fun _ => L v) (Icc 0 T) volume :=
    integrableOn_const isCompact_Icc.measure_ne_top
  have hi' : IntegrableOn (fun t => J (t,v)) (Icc 0 T) volume :=
    hi.mono' ((hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      (hv.mono fun _ h => by rwa [Real.norm_eq_abs])
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hu.time]
  exact hi'

/-- A full-measure set of velocities on which all time translations obey the
integral equation, including translations by non-rational times. -/
theorem translated (hu : Window u T C a E) :
    ∀ᵐ v : Velocity, ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      u t v = u s v + ∫ r in s..t, Q sphereRate (u r) (u r) v := by
  filter_upwards [hu.equation,hu.interval] with v he hi s t hs hst ht
  have hk (r : ℝ) (hr : r ∈ Icc 0 T) :
      IntervalIntegrable (fun r => Q sphereRate (u r) (u r) v) volume 0 r :=
    hi.mono_set (by rw [uIcc_of_le hr.1,uIcc_of_le hu.time]; exact Icc_subset_Icc le_rfl hr.2)
  have hs' : s ∈ Icc 0 T := ⟨hs,hst.trans ht⟩
  have ht' : t ∈ Icc 0 T := ⟨hs.trans hst,ht⟩
  rw [← intervalIntegral.integral_interval_sub_left (hk t ht') (hk s hs'),he t ht',he s hs']
  ring

theorem persist (hu : Window u T C a E) :
    ∀ᵐ v : Velocity, ∀ s t K, 0 ≤ s → s ≤ t → t ≤ T → (‖v‖ + √E)*(t-s) ≤ K →
      exp (-K) * u s v ≤ u t v := by
  filter_upwards [hu.translated] with v he s t K hs hst ht hk
  have hm (r : ℝ) (hr : r ∈ Icc 0 (t-s)) : s+r ∈ Icc 0 T :=
    ⟨add_nonneg hs hr.1,by linarith [hr.2]⟩
  have hv := survival (y := fun r => u (s+r) v)
    (J := fun r => Q sphereRate (u (s+r)) (u (s+r)) v) (sub_nonneg.mpr hst)
    (show 0 ≤ ‖v‖+√E by positivity) (fun r hr => hu.nonneg (hm r hr) v)
    (fun r hr => by
      dsimp only
      rw [intervalIntegral.integral_comp_add_left (fun z => Q sphereRate (u z) (u z) v),add_zero]
      exact he s _ hs (le_add_of_nonneg_right hr.1) (hm r hr).2)
    (fun r hr => (hu.kinetic _ (hm r hr)).loss_bound v)
  dsimp only at hv
  rw [add_zero,show s+(t-s) = t by ring,neg_mul,mul_comm] at hv
  exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hk))
    (hu.nonneg ⟨hs,hst.trans ht⟩ v)).trans hv

theorem persist_piece (hu : Window u T C a E) (hs : 0 ≤ s) (ht : t ≤ T)
    (hf : Piece f R) (hR : 0 ≤ R) (hf' : f ≤ᵐ[volume] u s)
    (hk : (2*R + √E)*(t-s) ≤ K) (hr : r ∈ Icc s t) :
    (fun x => exp (-K) * f x) ≤ᵐ[volume] u r := by
  filter_upwards [hu.persist,hf'] with v hv hv'
  by_cases h : ‖v‖ ≤ R
  · refine (mul_le_mul_of_nonneg_left hv' (exp_pos _).le).trans
      (hv s r K hs hr.1 (hr.2.trans ht) ?_)
    exact (mul_le_mul (add_le_add (by linarith) le_rfl) (sub_le_sub hr.2 le_rfl)
      (sub_nonneg.mpr hr.1) (by positivity)).trans hk
  rw [hf.support v (lt_of_not_ge h),mul_zero]
  exact hu.nonneg ⟨hs.trans hr.1,hr.2.trans ht⟩ v

end Window

end HSL
end FengWangKac.Boltzmann
