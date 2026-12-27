import FengWangKac.SharpFirstFourth
import FengWangKac.SharpCrossCoercive

/-! # Eighth moments of the relative logarithmic gradient at a smoothed sample -/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Balance
open DualFlux Cross Common

variable {N r : ℕ} {l L G H p M B D c Q : ℝ} {f g ψ : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {φ : Velocity → Velocity}

theorem eighth_coordinate (x : Velocity) : ‖x‖^8 ≤ 27 * ∑ i, (x i)^8 := by
  have he := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin 3 => (1:ℝ)) (fun i => (x i)^4)
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    Nat.cast_ofNat,← pow_mul,show 4*2 = 8 by decide] at he
  have hu := pow_le_pow_left₀ (by positivity) (First.fourth_coordinate x) 2
  linarith only [he,hu]

theorem phi_cont (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ v, 0 ≤ g v) (hq : ∀ v, 0 < f v) :
    ContDiff ℝ ∞ (First.phi g f) := by
  rw [← First.gradient_psi (hg.differentiable (by simp)) (hf.differentiable (by simp)) hp hq]
  exact Bernstein.smooth_gradient (First.psi_smooth hg hf hp hq)

theorem sample_eighth (hl : 0 < l) (hL : 0 < L) (hc : 0 < c) (hQ : 0 < Q)
    (x : Sample l L G H c Q) :
    Integrable (fun v => ‖First.phi x.g x.now.ref v‖^8 * x.sum v) := by
  let φ := First.phi x.g x.now.ref
  have hi (i : Fin 3) : Integrable (fun v => (φ v i)^8 * x.sum v) := by
    obtain ⟨C,_,ha⟩ := Sample.relative_score hl hL G H hc hQ [] i (8:ℝ) (by norm_num)
    have hm : Common.Moment x.sum (fun v => x.now.h^1 * φ v i) 8 C := by
      simpa only [HigherBernstein.nil,List.length_nil,zero_add] using ha x
    have hu := (hm.unscale x.now.small (by norm_num) (fun v => (x.positive v).le)).1
    simpa only [show (8:ℝ) = ↑(8:ℕ) by norm_num,Real.rpow_natCast,
      Even.pow_abs (by decide : Even 8)] using hu
  have hφ := (phi_cont x.smooth x.now.smooth x.nonneg x.now.positive).continuous
  have hj := (integrable_finset_sum univ fun i _ => hi i).const_mul (27:ℝ)
  refine hj.mono' ((hφ.norm.pow 8).mul x.sum_smooth.continuous).aestronglyMeasurable ?_
  filter_upwards with v
  have hp := x.positive v
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖φ v‖^8 * x.sum v),← sum_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (eighth_coordinate _) hp.le

end FengWangKac.Sharp.Balance
