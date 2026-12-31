import FengWangKac.BoltzmannHSLzDefs

/-! # A volume bound for exceptional directions of the collision partner -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.LocalCap
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {v₀ v w x y z X Y Z U D' : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : Pair} {b : Angular} {W : Pair → ℝ} {S : Shell}

def cone (v : Velocity) (d : Direction) (r A : ℝ) :=
  {w : Velocity | speed (v,w) < A ∧ incoming (v,w) ∈ HSL.cap (d:Velocity) r}

theorem cone_meas (v : Velocity) (d : Direction) (r A : ℝ) : MeasurableSet (cone v d r A) := by
  have hm : Measurable (fun w : Velocity => (v,w)) := measurable_const.prodMk measurable_id
  exact ((continuous_speed.measurable.comp hm) measurableSet_Iio).inter
    ((measurable_incoming.comp hm) (HSL.cap_meas _ _))

theorem cone_bound (v : Velocity) (d : Direction) (hr : r ∈ Ioc (0:ℝ) 1) (hA : 0 < A) :
    volume.real (cone v d r A) ≤ 12*π*r^2 * (A^3/3) := by
  let u : Radius := ⟨A,hA⟩
  let G := fun p : Direction × Radius => v - (p.2 : ℝ) • (p.1 : Velocity)
  have hp : MeasurePreserving G (surface.prod radial) volume :=
    (volume.measurePreserving_sub_left v).comp polar_preserving
  have hb : radial (Iio u) ≠ ⊤ := by
    rw [radial,Measure.volumeIoiPow_apply_Iio]
    exact ENNReal.ofReal_ne_top
  have hs : G ⁻¹' cone v d r A ⊆ HSL.cap (d:Velocity) r ×ˢ Iio u := by
    rintro ⟨σ,t⟩ ht
    have he : relative (v,G (σ,t)) = (t:ℝ) • (σ:Velocity) := sub_sub_cancel _ _
    have hv : speed (v,G (σ,t)) = (t:ℝ) := by
      rw [speed,he,norm_smul,unit_norm,mul_one,Real.norm_of_nonneg t.property.le]
    have hi : incoming (v,G (σ,t)) = σ := by
      apply Subtype.ext
      rw [incoming_eq (hv.trans_ne t.property.ne'),hv,he,inv_smul_smul₀ t.property.ne']
    exact ⟨hi ▸ ht.2,hv.symm.trans_lt ht.1⟩
  rw [← hp.measureReal_preimage (cone_meas _ _ _ _).nullMeasurableSet]
  have hu : (surface.prod radial) (HSL.cap (d:Velocity) r ×ˢ Iio u) ≠ ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top (measure_ne_top _ _) hb
  have ht : radial.real (Iio u) = A^3/3 := by
    rw [radial,Measure.real,Measure.volumeIoiPow_apply_Iio]
    norm_num [u,ENNReal.toReal_ofReal (by positivity : 0 ≤ A^3/3)]
  refine (measureReal_mono hs hu).trans ?_
  rw [measureReal_prod_prod,ht]
  exact mul_le_mul_of_nonneg_right (HSL.cap_area (unit_norm d) hr.1 hr.2).2 (by positivity)

def bad (v : Velocity) (d : Direction) (r A : ℝ) :=
  closedBall v r ∪ cone v d r A ∪ cone v (-d) r A

def coneCost (r A : ℝ) := (π*4/3)*r^3 + 2*(12*π*r^2 * (A^3/3))

theorem bad_meas (v : Velocity) (d : Direction) (r A : ℝ) :
    MeasurableSet (bad v d r A) :=
  (measurableSet_closedBall.union (cone_meas _ _ _ _)).union (cone_meas _ _ _ _)

theorem cone_subset (v : Velocity) (d : Direction) (r A : ℝ) :
    cone v d r A ⊆ closedBall v A := by
  intro w hw
  rw [mem_closedBall,dist_comm,dist_eq_norm]
  exact hw.1.le

theorem bad_finite (v : Velocity) (d : Direction) (r A : ℝ) :
    volume (bad v d r A) ≠ ⊤ := by
  have h : bad v d r A ⊆ closedBall v (max r A) := by
    have h₁ := closedBall_subset_closedBall (x := v) (le_max_left r A)
    have h₂ := closedBall_subset_closedBall (x := v) (le_max_right r A)
    exact union_subset (union_subset h₁ ((cone_subset _ _ _ _).trans h₂))
      ((cone_subset _ _ _ _).trans h₂)
  exact (lt_of_le_of_lt (measure_mono h) measure_closedBall_lt_top).ne

theorem bad_bound (v : Velocity) (d : Direction) (hr : r ∈ Ioc (0:ℝ) 1) (hA : 0 < A) :
    volume.real (bad v d r A) ≤ coneCost r A := by
  apply (measureReal_union_le _ _).trans
  apply (add_le_add (measureReal_union_le _ _) (cone_bound v (-d) hr hA)).trans
  rw [volume_velocity_ball _ hr.1.le]
  unfold coneCost
  linarith only [cone_bound v d hr hA]

theorem choose_cone (A T : ℝ) :
    ∃ r ∈ Ioc (0:ℝ) 1, T * coneCost r A ≤ 1/4 := by
  have hc : Continuous (fun r => T * coneCost r A) := by unfold coneCost; fun_prop
  have ht := hc.continuousWithinAt (x := 0) (s := Ioi (0:ℝ))
  have hp : ∀ᶠ r in 𝓝[>] (0:ℝ), (0:ℝ) < r := self_mem_nhdsWithin
  have hl : ∀ᶠ r in 𝓝[>] (0:ℝ), r < 1 := nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
  have h : T * coneCost 0 A < 1/4 := by norm_num [coneCost]
  obtain ⟨r,⟨hr,hr'⟩,hs⟩ := ((hp.and hl).and (ht.tendsto.eventually (gt_mem_nhds h))).exists
  exact ⟨r,⟨hr,hr'.le⟩,hs.le⟩

end Fisher.LocalCap
end FengWangKac.Boltzmann
