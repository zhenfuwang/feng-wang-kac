import FengWangKac.BoltzmannHSELocal

/-! # Restriction, restart and concatenation of hard-sphere solutions -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann.HSE
open HardRelaxation

variable {u u' : ℝ → Velocity → ℝ} {f g : Velocity → ℝ}
variable {c C a A c' C' a' A' K E T S t r D δ : ℝ} {v w : Velocity}

def splice (u u' : ℝ → Velocity → ℝ) (T t : ℝ) :=
  if t ≤ T then u t else u' (t-T)

theorem splice_left (u u' : ℝ → Velocity → ℝ) (h : t ≤ T) : splice u u' T t = u t :=
  if_pos h

theorem splice_right (h : u' 0 = u T) (ht : T ≤ t) : splice u u' T t = u' (t-T) := by
  rcases ht.eq_or_lt with e|he
  · subst t
    rw [splice_left _ _ le_rfl,sub_self,h]
  exact if_neg he.not_ge

theorem splice_measurable (hm : Measurable (Function.uncurry u))
    (hm' : Measurable (Function.uncurry u')) (T : ℝ) :
    Measurable (Function.uncurry (splice u u' T)) := by
  change Measurable (fun z : ℝ × Velocity => (if z.1 ≤ T then u z.1 else u' (z.1-T)) z.2)
  simp_rw [ite_apply]
  exact Measurable.ite (measurable_fst measurableSet_Iic) hm
    (hm'.comp ((measurable_fst.sub measurable_const).prodMk measurable_snd))

namespace Strip

theorem rebind (hu : Strip u T C a E) (hC : 0 < C') (ha : 0 < a')
    (hb : ∀ t ∈ Icc 0 T, ∀ v, u t v ≤ bell C' a' v) : Strip u T C' a' E :=
  {hu with upper_pos := hC, decay := ha, upper := hb}

theorem window (hu : Strip u T C a E) (hr : 0 ≤ r) (hS : 0 ≤ S) (hs : S+r ≤ T) :
    Strip (fun t => u (t+r)) S C a E := by
  have hh (t : ℝ) (ht : t ∈ Icc 0 S) : t+r ∈ Icc 0 T :=
    ⟨add_nonneg ht.1 hr,(add_le_add_right ht.2 _).trans hs⟩
  obtain ⟨c,hc,A,hA,hl⟩ := hu.lower
  refine ⟨hS,hu.upper_pos,hu.decay,hu.measurable.comp
      ((measurable_fst.add measurable_const).prodMk measurable_snd),
    fun _ ht => hu.kinetic _ (hh _ ht),fun _ ht => hu.upper _ (hh _ ht),
    ⟨c,hc,A,hA,fun _ ht => hl _ (hh _ ht)⟩,?_⟩
  intro t ht v
  have ht' := hh _ ht
  have hr' : r ∈ Icc 0 T := ⟨hr,(le_add_of_nonneg_left ht.1).trans ht'.2⟩
  rw [intervalIntegral.integral_comp_add_right (fun s => Q sphereRate (u s) (u s) v),
    zero_add,← intervalIntegral.integral_interval_sub_left ((hu.restrict ht').interval v)
      ((hu.restrict hr').interval v),hu.equation _ ht',hu.equation _ hr']
  ring

theorem splice_equation (hu : Strip u T C a E) (hu' : Strip u' S C' a' E)
    (h : u' 0 = u T) (ht : t ∈ Icc 0 (T+S)) (v : Velocity) :
    splice u u' T t v = splice u u' T 0 v +
      ∫ r in (0:ℝ)..t, Q sphereRate (splice u u' T r) (splice u u' T r) v := by
  rw [splice_left _ _ hu.time]
  let F (r : ℝ) := Q sphereRate (splice u u' T r) (splice u u' T r) v
  have he (r : ℝ) (hr : r ≤ T) : F r = Q sphereRate (u r) (u r) v := by
    unfold F
    rw [splice_left _ _ hr]
  rcases le_total t T with hs|hs
  · rw [splice_left _ _ hs,hu.equation t ⟨ht.1,hs⟩]
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    exact fun _ hr => (he _ (hr.2.trans hs)).symm
  have h₁ : EqOn F (fun r => Q sphereRate (u r) (u r) v) (uIcc 0 T) := by
    rw [uIcc_of_le hu.time]
    exact fun _ hr => he _ hr.2
  have h₂ : EqOn F (fun r => Q sphereRate (u' (r-T)) (u' (r-T)) v) (uIcc T t) := by
    rw [uIcc_of_le hs]
    intro r hr
    unfold F
    rw [splice_right h hr.1]
  have hi : IntervalIntegrable F volume 0 T :=
    (hu.interval v).congr (h₁.symm.mono uIoc_subset_uIcc)
  have hr : t-T ∈ Icc 0 S := ⟨sub_nonneg.mpr hs,by linarith only [ht.2]⟩
  have hj : IntervalIntegrable F volume T t := by
    have hk := ((hu'.restrict hr).interval v).comp_sub_right T
    rw [zero_add,sub_add_cancel] at hk
    exact hk.congr (h₂.symm.mono uIoc_subset_uIcc)
  change _ = u 0 v + ∫ r in (0:ℝ)..t, F r
  rw [← intervalIntegral.integral_add_adjacent_intervals hi hj,
    intervalIntegral.integral_congr h₁,intervalIntegral.integral_congr h₂,
    intervalIntegral.integral_comp_sub_right (fun r => Q sphereRate (u' r) (u' r) v),
    sub_self,splice_right h hs,hu'.equation _ hr,h,
    hu.equation T (right_mem_Icc.mpr hu.time) v,add_assoc]


theorem splice_strip (hu : Strip u T C a E) (hu' : Strip u' S C' a' E)
    (h : u' 0 = u T) :
    Strip (splice u u' T) (T+S) (max C C') (min a a') E := by
  have hC : 0 < max C C' := hu.upper_pos.trans_le (le_max_left _ _)
  have hb {P : (Velocity → ℝ) → Prop} (hs : ∀ t ∈ Icc 0 T, P (u t))
      (hs' : ∀ t ∈ Icc 0 S, P (u' t)) (t) (ht : t ∈ Icc 0 (T+S)) :
      P (splice u u' T t) := by
    rcases le_total t T with hl|hl
    · rw [splice_left _ _ hl]
      exact hs _ ⟨ht.1,hl⟩
    rw [splice_right h hl]
    exact hs' _ ⟨sub_nonneg.mpr hl,by linarith only [ht.2]⟩
  obtain ⟨c,hc,A,hA,hl⟩ := hu.lower
  obtain ⟨c',hc',A',hA',hl'⟩ := hu'.lower
  refine ⟨add_nonneg hu.time hu'.time,hC,lt_min hu.decay hu'.decay,
    splice_measurable hu.measurable hu'.measurable _,hb (P := fun f => KineticBound f E) hu.kinetic hu'.kinetic,?_,
    ⟨min c c',lt_min hc hc',max A A',hA.trans_le (le_max_left _ _),?_⟩,
    fun t ht v => hu.splice_equation hu' h ht v⟩
  · apply hb (P := fun f => ∀ v, f v ≤ bell (max C C') (min a a') v)
    · exact fun t ht v => (hu.upper t ht v).trans (bell_order hC.le
        (le_max_left _ _) (min_le_left _ _) v)
    exact fun t ht v => (hu'.upper t ht v).trans (bell_order hC.le
      (le_max_right _ _) (min_le_right _ _) v)
  apply hb (P := fun f => ∀ v, bell (min c c') (max A A') v ≤ f v)
  · exact fun t ht v => (bell_order hc.le (min_le_left _ _)
      (le_max_left _ _) v).trans (hl t ht v)
  exact fun t ht v => (bell_order hc'.le (min_le_right _ _)
    (le_max_right _ _) v).trans (hl' t ht v)

end Strip

end FengWangKac.Boltzmann.HSE
