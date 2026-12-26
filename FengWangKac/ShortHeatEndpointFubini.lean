import FengWangKac.ShortHeatEndpointBasic

/-!
# Moving the heat kernel between the observable and the density

The absolute double integral is finite for any measurable observable
of at most quadratic growth. Symmetry and Fubini then move the heat
operator onto that observable.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.ShortLog

open ShortHeat

variable {s α M : ℝ} {φ g : Velocity → ℝ}

theorem kernel_pair_integrable (hα : 0 < α) (hg : Admissible α g)
    (hs : 0 < s) (hm : Measurable φ) (hb : ∀ v, ‖φ v‖ ≤ M * bracket v ^ 2) :
    Integrable (fun p : Velocity × Velocity => φ p.1 * (kernel s (p.1-p.2) * g p.2))
      (volume.prod volume) := by
  have hm' : Measurable (fun p : Velocity × Velocity => φ p.1 * (kernel s (p.1-p.2) * g p.2)) :=
    (hm.comp measurable_fst).mul (((kernel_continuous s).measurable.comp
    (measurable_fst.sub measurable_snd)).mul (hg.measurable.comp measurable_snd))
  refine (integrable_prod_iff hm'.aestronglyMeasurable).mpr
    ⟨ae_of_all _ fun v => (flow_integrable hg.integrable hs v).const_mul (φ v),?_⟩
  refine (mul_flow_integrable hα hg hs hm hb).norm.congr ?_
  filter_upwards with v
  rw [norm_mul,Real.norm_of_nonneg (hg.flow_pos hs v).le,flow,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hg.bounds] with y hy
  rw [norm_mul,Real.norm_of_nonneg (mul_nonneg (kernel_pos hs _).le hy.1)]

theorem flow_mul (hα : 0 < α) (hg : Admissible α g)
    (hs : 0 < s) (hm : Measurable φ) (hb : ∀ v, ‖φ v‖ ≤ M * bracket v ^ 2) :
    Integrable (fun v => φ v * flow g s v) ∧ Integrable (fun v => flow φ s v * g v) ∧
      (∫ v, φ v * flow g s v) = ∫ v, flow φ s v * g v := by
  let J := fun p : Velocity × Velocity => φ p.1 * (kernel s (p.1-p.2) * g p.2)
  have hi : Integrable J (volume.prod volume) := kernel_pair_integrable hα hg hs hm hb
  have hr : (fun v => flow φ s v * g v) = fun v => ∫ x, J (x,v) := by
    funext v
    rw [flow,← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with x
    simp only [J,kernel,norm_sub_rev v x]
    ring
  have hl : (fun v => φ v * flow g s v) = fun v => ∫ y, J (v,y) := by
    funext v
    rw [flow,← integral_const_mul]
  rw [hr,hl]
  exact ⟨hi.integral_prod_left,hi.integral_prod_right,
    (integral_prod J hi).symm.trans (integral_prod_symm J hi)⟩

end FengWangKac.ShortLog
