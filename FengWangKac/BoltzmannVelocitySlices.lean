import FengWangKac.BoltzmannCollisionCongr
import FengWangKac.BoltzmannHardReference

/-! # From equality at each time to a common set of velocity representatives -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B : ℝ → ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {X Y : ℝ → State n} {C' a' : ℝ}
variable {g : Velocity → ℝ} {d m l r δ q : ℝ}
variable {E c₀ C₀ a₀ A₀ c₁ A₁ : ℝ}
variable {u' : ℝ → Velocity → ℝ}

theorem velocity_slices (hu : Measurable (Function.uncurry u))
    (hu' : Measurable (Function.uncurry u')) (h : ∀ t ∈ Icc 0 T, u t =ᵐ[volume] u' t) :
    ∀ᵐ v ∂volume, ∀ᵐ t ∂volume, t ∈ Icc 0 T → u t v = u' t v := by
  have hh : MeasurableSet {p : ℝ × Velocity | p.1 ∈ Icc 0 T → u p.1 p.2 = u' p.1 p.2} := by
    simp only [imp_iff_not_or,setOf_or]
    exact (measurable_fst measurableSet_Icc).compl.union (measurableSet_eq_fun hu hu')
  apply (Measure.ae_ae_comm hh).mp
  filter_upwards with t
  by_cases ht : t ∈ Icc 0 T
  · exact (h t ht).mono fun _ hz _ => hz
  exact ae_of_all _ fun _ ht' => (ht ht').elim

theorem GaussianCurve.hard_interval (hu : GaussianCurve u T c C a A)
    (hb : b.Cutoff) (hγ : 0 < γ) (hγ' : γ ≤ 1) (v : Velocity) :
    IntervalIntegrable (fun t => Q (full b γ) (u t) (u t) v) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hu.time]
  refine (integrableOn_const (C := collisionBound C (a/2) (hardScale b a))
    (measure_Icc_lt_top (a := (0:ℝ)) (b := T)).ne).mono'
    ((measurable_Q _ hu.measurable).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact (Real.norm_eq_abs _).le.trans ((hu.bounds t ht).hard_collision
    (hu.density t ht) hb hγ hγ' v)

theorem SolvesCutoff.continuous_slices (hq : SolvesCutoff W u T) (ht : 0 ≤ T)
    (hu : Measurable (Function.uncurry u)) (hu' : Measurable (Function.uncurry u'))
    (h : ∀ t ∈ Icc 0 T, u t =ᵐ[volume] u' t)
    (hi : ∀ v, IntervalIntegrable (fun t => Q W (u' t) (u' t) v) volume 0 T) :
    ∀ᵐ v ∂volume, ContinuousOn (fun t => u t v) (Icc 0 T) := by
  have he := velocity_slices (measurable_Q W hu) (measurable_Q W hu')
    (T := T) (fun t ht => Q_congr W (h t ht))
  filter_upwards [hq,he] with v hv hv'
  have hc := intervalIntegral.continuousOn_primitive_interval' (hi v) left_mem_uIcc
  rw [uIcc_of_le ht] at hc
  refine (continuousOn_const (c := u 0 v) |>.add hc).congr ?_
  intro t ht'
  dsimp only
  rw [hv t ht']
  congr 1
  apply intervalIntegral.integral_congr_ae
  rw [uIoc_of_le ht'.1]
  filter_upwards [hv'] with r hr hs
  exact hr ⟨hs.1.le,hs.2.trans ht'.2⟩

theorem uniform_slices (ht : 0 ≤ T) (hu : Measurable (Function.uncurry u))
    (hu' : Measurable (Function.uncurry u')) (h : ∀ t ∈ Icc 0 T, u t =ᵐ[volume] u' t)
    (hc : ∀ᵐ v ∂volume, ContinuousOn (fun t => u t v) (Icc 0 T))
    (hc' : ∀ᵐ v ∂volume, ContinuousOn (fun t => u' t v) (Icc 0 T)) :
    ∀ᵐ v ∂volume, ∀ t ∈ Icc 0 T, u t v = u' t v := by
  rcases ht.eq_or_lt with he|he
  · subst T
    simpa using h 0 ⟨le_rfl,le_rfl⟩
  filter_upwards [hc,hc',velocity_slices hu hu' h] with v hv hv' hm
  exact fun _ ht => Measure.eqOn_Icc_of_ae_eq volume he.ne
    ((ae_restrict_iff' measurableSet_Icc).mpr hm) hv hv' ht

end FengWangKac.Boltzmann
