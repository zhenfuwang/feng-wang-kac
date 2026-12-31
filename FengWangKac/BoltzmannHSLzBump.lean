import FengWangKac.BoltzmannHSLzFlow
import FengWangKac.BoltzmannHSLCap
import FengWangKac.BoltzmannFisherRotation

/-! # A differentiable cutoff on chordal caps -/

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


theorem posPart_square (r : ℝ) :
    HasDerivAt (fun t : ℝ => (max 0 t)^2) (2 * max 0 r) r := by
  rcases lt_trichotomy r 0 with hr|rfl|hr
  · rw [max_eq_left hr.le,mul_zero]
    refine (hasDerivAt_const _ (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hr] with t ht
    simp [max_eq_left (le_of_lt ht)]
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have hh : Tendsto (fun t : ℝ => max 0 t) (𝓝[≠] 0) (𝓝 (max 0 0)) :=
      (continuous_const.max continuous_id).continuousWithinAt
    rw [max_self,mul_zero]
    refine (show Tendsto (fun t : ℝ => max 0 t) (𝓝[≠] 0) (𝓝 0) by simpa using hh).congr' ?_
    filter_upwards with t
    rcases le_or_gt t 0 with ht|ht
    · simp [max_eq_left ht]
    simp [max_eq_right ht.le,pow_two,ht.ne']
  rw [max_eq_right hr.le]
  have he : HasDerivAt (fun x : ℝ => x^2) (2*r) r := by
    simpa using (hasDerivAt_id' r).pow 2
  refine he.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hr] with t ht
  simp [max_eq_right (le_of_lt ht)]

def bump (d : Direction) (δ : ℝ) (e : Direction) :=
  max 0 (1 - ‖(e:Velocity)-d‖^2/δ^2)

def slope (X : Velocity) (d : Direction) (δ : ℝ) (e : Direction) :=
  -4 * bump d δ e * ⟪(e:Velocity)-d,cross X e⟫_ℝ / δ^2

theorem bump_cont (d : Direction) (δ : ℝ) : Continuous (bump d δ) := by
  unfold bump
  fun_prop

theorem slope_cont (X : Velocity) (d : Direction) (δ : ℝ) :
    Continuous (slope X d δ) := by
  have hh := bump_cont d δ
  have ht : Continuous (fun e : Direction => cross X e) :=
    (twist X).continuous.comp continuous_subtype_val
  exact ((continuous_const.mul hh).mul
    ((continuous_subtype_val.sub continuous_const).inner (𝕜 := ℝ) ht)).div_const _

theorem bump_deriv (X : Velocity) (e d : Direction) (δ t : ℝ) :
    HasDerivAt (fun s => bump d δ (rotate (flow X s) e)^2)
      (slope X d δ (rotate (flow X t) e)) t := by
  have hd := ((((flow_deriv X e t).sub_const (d:Velocity)).norm_sq).div_const (δ^2)).const_sub 1
  refine (posPart_square _).comp t hd |>.congr_deriv ?_
  change 2 * bump d δ (rotate (flow X t) e) *
    -(2 * ⟪(rotate (flow X t) e:Velocity)-d,cross X (rotate (flow X t) e)⟫_ℝ / δ^2) = _
  unfold slope
  ring

theorem bump_mem (d e : Direction) (δ : ℝ) : bump d δ e ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (sub_le_self _ (by positivity))⟩

theorem bump_large (hd : 0 < δ) (he : e ∈ HSL.cap (d:Velocity) (δ/2)) :
    1/2 ≤ bump d δ e ^ 2 := by
  have hh := pow_le_pow_left₀ (norm_nonneg _) (show ‖(e:Velocity)-d‖ ≤ δ/2 from he) 2
  have hp : 3/4 ≤ bump d δ e := by
    refine le_trans ?_ (le_max_right _ _)
    rw [le_sub_iff_add_le,← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
    linarith
  nlinarith

theorem bump_zero (hd : 0 < δ) (he : e ∉ HSL.cap (d:Velocity) δ) :
    bump d δ e = 0 := by
  have hh : δ < ‖(e:Velocity)-d‖ := lt_of_not_ge he
  refine max_eq_left (sub_nonpos.mpr ?_)
  rw [le_div_iff₀ (by positivity),one_mul]
  gcongr

theorem slope_le (X : Velocity) (hd : 0 < δ) (he : e ∈ HSL.cap (d:Velocity) δ) :
    |slope X d δ e| ≤ 4 * bump d δ e * ‖X‖ / δ := by
  have hn := (bump_mem d e δ).1
  have hh := abs_real_inner_le_norm ((e:Velocity)-d) (cross X e)
  have ht : |⟪(e:Velocity)-d,cross X e⟫_ℝ| ≤ δ * ‖X‖ := by
    refine hh.trans (mul_le_mul he ?_ (norm_nonneg _) hd.le)
    simpa using Fisher.cross_bound X e
  rw [slope,abs_div,abs_mul,abs_mul,abs_of_nonneg hn,abs_of_nonneg (sq_nonneg δ),abs_neg,
    abs_of_pos (by norm_num : (0:ℝ)<4)]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity))
    (sq_nonneg _)).trans_eq ?_
  field_simp

end Fisher.LocalCap
end FengWangKac.Boltzmann
