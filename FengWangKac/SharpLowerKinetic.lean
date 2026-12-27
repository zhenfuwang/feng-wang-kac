import FengWangKac.SharpLowerPower
import FengWangKac.SharpDualAverage
import FengWangKac.SharpDualPolynomial

/-! # High moments of the normalized block momentum -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace FengWangKac.Sharp.Lower

variable {n k : ℕ} {F G X Y : Configuration n → ℝ} {a B C D M : ℝ}
open Rosenthal Ghost
variable {r : ℕ} {p l L : ℝ} {f : Velocity → ℝ}
open DualFlux
variable {A : Velocity →L[ℝ] Velocity}

/-- The quadratic form will be chosen from the precision of the initial Gaussian. -/
def quad (A : Velocity →L[ℝ] Velocity) (v : Velocity) := ⟪A v,v⟫_ℝ

def block (A : Velocity →L[ℝ] Velocity) (V : Configuration n) :=
  quad A (∑ i, V i) / n

def diagonal (A : Velocity →L[ℝ] Velocity) (i : Fin n) (V : Configuration n) :=
  quad A (V i)

theorem continuous_quad (A : Velocity →L[ℝ] Velocity) : Continuous (quad A) :=
  A.continuous.inner continuous_id

theorem continuous_block (A : Velocity →L[ℝ] Velocity) :
    Continuous (block (n := n) A) :=
  ((continuous_quad A).comp (continuous_finset_sum _ fun i _ => continuous_apply i)).div_const _

theorem continuous_diagonal (A : Velocity →L[ℝ] Velocity) (i : Fin n) :
    Continuous (diagonal A i) := (continuous_quad A).comp (continuous_apply i)

theorem quad_bound (A : Velocity →L[ℝ] Velocity) (v : Velocity) :
    |quad A v| ≤ ‖A‖ * ‖v‖^2 := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (A.le_opNorm _) (norm_nonneg _)

def normCost (l L : ℝ) (r : ℕ) := 1 + bracketCost l L (2*r)

theorem norm_moment (hl : 0 < l) (hL : 0 < L) (hr : 0 < r) (hf : GaussianProfile l L f) :
    Ghost.Moment (hf.toPositiveDensity.law : Measure Velocity) r
      (fun v => ‖v‖^2) (normCost l L r) := by
  have hr' := Nat.mul_pos (by decide : 0 < 2) hr
  obtain ⟨hi,hb⟩ := bracket_power hl hL hf hr'
  have hB := bracketCost_nonneg hl hL hr'
  have he (v : Velocity) : (‖v‖^2)^r ≤ bracket v ^ (2*r) := by
    rw [← pow_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_bracket v) _
  have hj : Integrable (fun v => (‖v‖^2)^r) (hf.toPositiveDensity.law : Measure Velocity) := by
    refine hi.mono' (by fun_prop) ?_
    filter_upwards with v
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (‖v‖^2)^r)]
    exact he v
  have hh : 1 ≤ normCost l L r := le_add_of_nonneg_right hB
  refine ⟨zero_le_one.trans hh,ae_of_all _ fun v => sq_nonneg _,by fun_prop,hj,?_⟩
  exact (integral_mono hj hi he).trans (hb.trans ((le_add_of_nonneg_left zero_le_one).trans
    (le_self_pow₀ hh hr.ne')))

theorem law_mean (hf : PositiveDensity f) (hm : (∫ v, f v • v) = 0) :
    (∫ v, v ∂(hf.law : Measure Velocity)) = 0 := by
  rw [PositiveDensity.law,ProbabilityMeasure.coe_mk,
    integral_withDensity_eq_integral_toReal_smul₀ hf.integrable.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hf.pos _).le]
  exact hm

theorem momentum_moment (hn : 0 < n) (hl : 0 < l) (hL : 0 < L) (hr : 0 < r)
    (hf : GaussianProfile l L f) (hm : (∫ v, f v • v) = 0) :
    Ghost.Moment (law (hf.toPositiveDensity.law : Measure Velocity) n) r
      (fun V => ‖∑ i, V i‖^2 / n) (copyCost r * normCost l L r) := by
  have hx := average_moment (U := fun z => z.2) hn hr continuous_snd.stronglyMeasurable
    0 (norm_moment hl hL hr hf)
  have he := hx.scale_left (Nat.cast_nonneg (α := ℝ) n)
  rw [mul_div_cancel₀ _ (Nat.cast_pos.mpr hn).ne'] at he
  apply he.congr
  filter_upwards with V
  simp only [fluctuation,law_mean hf.toPositiveDensity hm,sub_zero,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs]
  field_simp

end FengWangKac.Sharp.Lower
