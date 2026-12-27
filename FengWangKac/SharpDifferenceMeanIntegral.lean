import FengWangKac.SharpDifferenceThinEnergy

/-! # Measurability and mass of the local average -/

noncomputable section
open MeasureTheory Real Finset Metric
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Difference
open Higher HigherBernstein Bernstein Common

variable {l L G H c Q A B C h η : ℝ} {q m n : ℕ}
  {u s f g : Velocity → ℝ} {φ : Velocity → Velocity} {v w z : Velocity}

variable {X R E : ℝ}
variable {N D : ℝ}

def diskMass := volume.real disk

theorem diskMass_nonneg : 0 ≤ diskMass := measureReal_nonneg

theorem mean_measurable (hu : Measurable u) (R : ℝ) : Measurable (mean R u) := by
  have hm : Measurable (fun p : Velocity × Velocity => u (p.2 - R • p.1)) :=
    hu.comp (measurable_snd.sub (measurable_const.smul measurable_fst))
  exact (hm.stronglyMeasurable.integral_prod_left' (μ := volume.restrict disk)).measurable

theorem mean_integral (hu : Measurable u) (hi : Integrable u) (R : ℝ) :
    Integrable (mean R u) ∧ (∫ v, mean R u v) = diskMass * ∫ v, u v := by
  let J := fun p : Velocity × Velocity => u (p.2 - R • p.1)
  have hm : Measurable J := hu.comp (measurable_snd.sub (measurable_const.smul measurable_fst))
  have he (y : Velocity) : (∫ v, ‖u (v - R • y)‖) = ∫ v, ‖u v‖ :=
    integral_sub_right_eq_self (f := fun z => ‖u z‖) (R • y)
  have hj : Integrable J ((volume.restrict disk).prod volume) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨ae_of_all _ fun y =>
      (measurePreserving_sub_right volume (R • y)).integrable_comp_of_integrable hi,?_⟩
    simp only [J,he]
    exact integrableOn_const (isCompact_closedBall _ _).measure_ne_top
  refine ⟨hj.integral_prod_right,?_⟩
  unfold mean
  rw [← integral_integral_swap hj]
  change (∫ y in disk, ∫ v, u (v - R • y)) = _
  simp_rw [integral_sub_right_eq_self (f := u)]
  rw [setIntegral_const,smul_eq_mul,diskMass]

def localCost (q : ℕ) := diskMass * (2^q)^4

theorem localCost_nonneg (q : ℕ) : 0 ≤ localCost q :=
  mul_nonneg diskMass_nonneg (by positivity)

def averageSize (s : Velocity → ℝ) (φ : Velocity → Velocity) (q : ℕ) (R : ℝ) (v : Velocity) :=
  √(localCost q * mean R (fun z => ‖φ z‖^2 * s z) v / s v)

theorem average_nonneg (s : Velocity → ℝ) (φ : Velocity → Velocity) (q : ℕ) (R : ℝ)
    (v : Velocity) : 0 ≤ averageSize s φ q R v := sqrt_nonneg _

theorem average_energy (hs : Measurable s) (hp : ∀ z, 0 < s z)
    (hu : Energy s (fun z => ‖φ z‖) A) (q : ℕ) (R : ℝ) :
    Energy s (averageSize s φ q R) (localCost q * (diskMass * A)) := by
  have hm : Measurable (fun z => ‖φ z‖^2 * s z) := (hu.meas.pow_const 2).mul hs
  obtain ⟨hi,he⟩ := mean_integral hm hu.int R
  have h (v) : averageSize s φ q R v ^ 2 * s v =
      localCost q * mean R (fun z => ‖φ z‖^2 * s z) v := by
    have hx := mean_nonneg (u := fun z => ‖φ z‖^2 * s z)
      (fun z => mul_nonneg (sq_nonneg _) (hp z).le) R v
    rw [averageSize,sq_sqrt (div_nonneg (mul_nonneg (localCost_nonneg _) hx) (hp v).le),
      div_mul_cancel₀ _ (hp v).ne']
  refine ⟨((measurable_const.mul (mean_measurable hm R)).div hs).sqrt,average_nonneg _ _ _ _,?_,?_⟩
  · simp only [h]
    exact hi.const_mul _
  simp only [h,integral_const_mul,he]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu.bound diskMass_nonneg)
    (localCost_nonneg _)

end FengWangKac.Sharp.Difference
