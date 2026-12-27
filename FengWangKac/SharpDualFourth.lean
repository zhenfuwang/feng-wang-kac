import FengWangKac.SharpDualObservable
import FengWangKac.SharpDualGroupCost

/-! # Fourth moments of the passive affine data -/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace
namespace FengWangKac.Sharp.DualFlux
open Rosenthal Ghost Split

variable {N n m r : ℕ} {l L G H p M B D : ℝ} {f g : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A C F : Configuration N → Configuration N}
  {φ : Velocity → Velocity} {e : Split N n m} {q : Configuration n → AffineMode}

theorem fourth_sum {E : Type*} [NormedAddCommGroup E] (y : Fin n → E) :
    ‖∑ i, y i‖^4 ≤ (n:ℝ)^3 * ∑ i, ‖y i‖^4 := by
  have ha := norm_sum_square y
  have hb := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n => (1:ℝ)) (fun i => ‖y i‖^2)
  simp only [Fintype.card_fin,one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,
    ← pow_mul] at ha hb
  rw [show 4 = 2 * 2 by decide,pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) ha 2).trans ?_
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans_eq (by ring)

theorem fourth_sum_int {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {Y : Fin n → Configuration N → E}
    (hp : Integrable P) (hn : 0 ≤ᵐ[volume] P) (hm : ∀ i, Measurable (Y i))
    (hi : ∀ i, Integrable (fun V => ‖Y i V‖^4 * P V)) :
    Integrable (fun V => ‖∑ i, Y i V‖^4 * P V) := by
  have h := (integrable_finset_sum univ fun i _ => hi i).const_mul ((n:ℝ)^3)
  have ht := Finset.measurable_fun_sum (f := Y) univ fun i _ => hm i
  refine h.mono' ((ht.norm.pow_const 4).aestronglyMeasurable.mul hp.aestronglyMeasurable) ?_
  filter_upwards [hn] with V hv
  change 0 ≤ P V at hv
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖∑ i, Y i V‖^4 * P V),← sum_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (fourth_sum _) hv

theorem opposite_fourth {U : Velocity → AffineMode} (e : Split N n m)
    (hp : Integrable P) (hn : 0 ≤ᵐ[volume] P) (hu : Measurable U)
    (hi : ∀ i, Integrable (fun V => ‖U (V i)‖^4 * P V)) :
    Integrable (fun V => ‖opposite n U (passive e V)‖^4 * P V) := by
  simp only [opposite,norm_neg,passive,Function.comp_apply]
  exact fourth_sum_int hp hn (fun i => hu.comp (measurable_pi_apply (left e i)))
    (fun i => hi (left e i))

theorem metric_le_sq (v z : Velocity) : metricSq v z ≤ ‖z‖^2 := by
  rw [metricSq,FengWangKac.weight,inv_mul_le_iff₀ (by exact pow_pos (bracket_pos v) _)]
  have h := pow_le_pow_left₀ (norm_nonneg _) (Continuum.norm_cross_le v z) 2
  rw [mul_pow] at h
  have hb := mul_le_mul_of_nonneg_right (bracket_ge_one v)
    (mul_nonneg (sq_nonneg (bracket v)) (sq_nonneg ‖z‖))
  rw [one_mul] at hb
  refine le_trans ?_ (hb.trans_eq (by ring))
  rw [bracket_sq]
  linarith only [h]

end FengWangKac.Sharp.DualFlux
