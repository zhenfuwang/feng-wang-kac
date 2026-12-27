import FengWangKac.SharpCrossPotential
import FengWangKac.SharpDualPieces

/-! # Integrating one half of the near-field majorant -/

noncomputable section
open MeasureTheory Real
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Cross
open DualFlux

variable {N r : ℕ} {l L G H p M B D I c Q d : ℝ} {f g s : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {φ : Velocity → Velocity}

def nearMajor (d : ℝ) (s : Velocity → ℝ) (φ : Velocity → Velocity)
    (z : Velocity × Velocity) :=
  localWeight d z.1 z.2 * s z.2 * (cost φ z.1 * s z.1)

theorem major_nonneg (d : ℝ) (hs : ∀ v, 0 ≤ s v) (φ : Velocity → Velocity)
    (z : Velocity × Velocity) : 0 ≤ nearMajor d s φ z :=
  mul_nonneg (mul_nonneg (localWeight_nonneg _ _ _) (hs _))
    (mul_nonneg (metricSq_nonneg _ _) (hs _))

theorem major_integral (hd : 2*d ≤ 1) (hm : Measurable s) (hs : ∀ v, 0 ≤ s v)
    (hc : 0 < c) (ht : Common.Tail s c Q) (hh : Hardy s I)
    (hφ : Continuous φ) (hi : Integrable (fun v => cost φ v * s v)) :
    Integrable (nearMajor d s φ) ∧
    (∫ z, nearMajor d s φ z) ≤
      √(2*d) * nearCost c Q I * ∫ v, cost φ v * s v := by
  let K := √(2*d) * nearCost c Q I
  let F := nearMajor d s φ
  have hh' := potential hd hm hs hc ht hh
  have hp (z) : 0 ≤ F z := major_nonneg d hs φ z
  have hF : Measurable F := ((measurable_weight d).mul (hm.comp measurable_snd)).mul
    (((cost_measurable hφ).mul hm).comp measurable_fst)
  have he (v) : (∫ w, F (v,w)) ≤ K * (cost φ v * s v) := by
    simp only [F,nearMajor,integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hh' v).2 (mul_nonneg (metricSq_nonneg _ _) (hs v))
  have hx : Integrable (fun v => ∫ w, F (v,w)) := by
    refine (hi.const_mul K).mono' hF.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards with v
    rw [Real.norm_of_nonneg (integral_nonneg fun w => hp (v,w))]
    exact he v
  have hj : Integrable F (volume.prod volume) := by
    refine (integrable_prod_iff hF.aestronglyMeasurable).mpr ⟨ae_of_all _ fun v =>
      (hh' v).1.mul_const (cost φ v * s v),?_⟩
    simpa only [Real.norm_of_nonneg (hp _)] using hx
  refine ⟨hj,?_⟩
  change (∫ z, F z ∂volume.prod volume) ≤ K * ∫ v, cost φ v * s v
  rw [integral_prod F hj,← integral_const_mul]
  exact integral_mono hx (hi.const_mul K) he

end FengWangKac.Sharp.Cross
