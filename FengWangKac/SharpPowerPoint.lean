import FengWangKac.SharpPowerCutoff
import FengWangKac.SharpPowerMeasurable

/-!
# A local majorant for the power production

The only cost depending on the particle score is the original
unweighted collision form. The additional diagonal cost is independent
of time and has integral tending to zero.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac.Sharp.PowerLocal

variable {N : ℕ} {F G w : Configuration N → ℝ}
  {A U : Configuration N → Configuration N} {p v M B : ℝ} {V : Configuration N}

def costDensity (F G : Configuration N → ℝ)
    (A U : Configuration N → Configuration N) (p : ℝ) (V : Configuration N) :=
  collisionForm V (p • (A V - U V)) * powerDensity F G p V

def defectDensity (F G : Configuration N → ℝ)
    (A U : Configuration N → Configuration N) (w : Configuration N → ℝ) (p : ℝ)
    (V : Configuration N) :=
  powerDefect (A - U) U w p V * powerDensity F G p V

def constant (M : ℝ) := 100 * (1 + M) ^ 2

def major (M : ℝ) (A : Configuration N → Configuration N) (V : Configuration N) :=
  constant M * (1 + collisionForm V (A V))

theorem constant_pos (hM : 0 < M) : 0 < constant M := by unfold constant; positivity

theorem major_nonneg (M : ℝ) (A : Configuration N → Configuration N) (V : Configuration N) :
    0 ≤ major M A V := by
  have := collisionForm_nonneg V (A V)
  unfold major constant
  positivity

structure Point (F G : Configuration N → ℝ) (U : Configuration N → Configuration N)
    (w : Configuration N → ℝ) (p v M : ℝ) (V : Configuration N) : Prop where
  pos : 0 < M
  range : p ∈ Icc 1 2
  moment : |powerDensity F G p V| ≤ M
  source : |PowerLocal.source 1 (F V) (G V) p v (w V)| ≤ M
  entropy : |v * log (F V / G V) * powerDensity F G p V| ≤ M
  rate : |w V| ≤ M
  form : collisionForm V (U V) ≤ M

variable (h : Point F G U w p v M V)

private theorem absorb (V P Q : Configuration N) :
    |KacEntropyYoung.mixed V Q P| ≤ collisionForm V P + collisionForm V Q := by
  have ha := KacEntropyYoung.absorb zero_lt_one V P Q 1 1
  rw [mul_one,mul_one,abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num),
    one_pow,one_mul,one_mul,div_one,one_mul] at ha
  linarith [abs_nonneg (KacEntropyYoung.mixed V Q P)]

include h
theorem Point.form_bound (A : Configuration N → Configuration N) :
    collisionForm V (p • (A V - U V)) ≤ 8 * collisionForm V (A V) + 8 * M := by
  rw [ims_collisionForm_smul]
  have hq : p ^ 2 ≤ 4 := by nlinarith [h.range.1,h.range.2]
  refine (mul_le_mul_of_nonneg_right hq (collisionForm_nonneg _ _)).trans ?_
  linarith only [collisionForm_sub_le V (A V) (U V), h.form]

theorem Point.defect_bound (A : Configuration N → Configuration N) :
    |powerDefect (A - U) U w p V| ≤ 8 * collisionForm V (A V) + 10 * M := by
  rw [powerDefect,Pi.sub_apply,abs_neg]
  refine (abs_add_le _ _).trans ?_
  linarith only [absorb V (U V) (p • (A V - U V)),h.form_bound A,h.form,h.rate]

theorem Point.cost (A : Configuration N → Configuration N) :
    |costDensity F G A U p V| ≤ major M A V := by
  rw [costDensity,abs_mul,abs_of_nonneg (collisionForm_nonneg _ _)]
  refine (mul_le_mul (h.form_bound A) h.moment (abs_nonneg _)
    ((collisionForm_nonneg _ _).trans (h.form_bound A))).trans ?_
  unfold major constant
  have hq := collisionForm_nonneg V (A V)
  nlinarith [h.pos, mul_nonneg (sq_nonneg M) hq]

theorem Point.defect (A : Configuration N → Configuration N) :
    |defectDensity F G A U w p V| ≤ major M A V := by
  rw [defectDensity,abs_mul]
  refine (mul_le_mul (h.defect_bound A) h.moment (abs_nonneg _)
    ((abs_nonneg _).trans (h.defect_bound A))).trans ?_
  unfold major constant
  have hq := collisionForm_nonneg V (A V)
  nlinarith [h.pos, mul_nonneg (sq_nonneg M) hq]

theorem Point.rate_bound (A : Configuration N → Configuration N) :
    |powerRateDensity F G (A - U) U w p v V| ≤ major M A V := by
  have hp := h.range
  have he : |p - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hp.1,hp.2]
  have hi : |-(p⁻¹)| ≤ 1 := by
    rw [abs_neg,abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le hp.1))]
    exact inv_le_one_of_one_le₀ hp.1
  rw [powerRateDensity,powerRate,Pi.sub_apply,add_mul]
  refine (abs_add_le _ _).trans ((add_le_add
    (b := (8 * collisionForm V (A V) + 8 * M + (8 * collisionForm V (A V) + 10 * M)) * M)
    ?_ h.entropy).trans ?_)
  · rw [abs_mul,abs_mul]
    refine mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) he).trans
      ((abs_add_le _ _).trans (add_le_add ?_ (h.defect_bound A)))) h.moment
      (abs_nonneg _) ?_
    · rw [abs_mul,abs_of_nonneg (collisionForm_nonneg _ _)]
      exact (mul_le_of_le_one_left (collisionForm_nonneg _ _) hi).trans (h.form_bound A)
    · exact add_nonneg ((collisionForm_nonneg _ _).trans (h.form_bound A))
        ((abs_nonneg _).trans (h.defect_bound A))
  · unfold major constant
    have hq := collisionForm_nonneg V (A V)
    nlinarith [h.pos, mul_nonneg (sq_nonneg M) hq]

theorem Point.production (A : Configuration N → Configuration N) (B : ℝ) (n : ℕ) :
    |PowerLocal.production (mask B n) F G A U w p v V| ≤
      2 * major M A V + constant M * diagonalEnergy n V := by
  have hp : |p| ≤ 2 := by rw [abs_of_pos (zero_lt_one.trans_le h.range.1)]; exact h.range.2
  have he := mask_range B n V
  have hq := collisionForm_nonneg V (A V)
  have hd : 0 ≤ diagonalEnergy n V := collisionForm_nonneg _ _
  have h₁ : |mask B n V * powerRateDensity F G (A - U) U w p v V| ≤ major M A V := by
    rw [abs_mul,abs_of_nonneg he.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) he.2).trans (h.rate_bound A)
  rw [PowerLocal.production]
  refine (abs_sub _ _).trans ((add_le_add
    (d := (2 * M) * (collisionForm V (A V) + diagonalEnergy n V)) h₁ ?_).trans ?_)
  · rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul hp h.moment (abs_nonneg _) (by norm_num))
      (mask_flux B n V (A V)) (abs_nonneg _) (mul_nonneg (by norm_num) h.pos.le)
  · unfold major constant
    nlinarith [h.pos, mul_nonneg (sq_nonneg M) hq, mul_nonneg (sq_nonneg M) hd]

end FengWangKac.Sharp.PowerLocal
