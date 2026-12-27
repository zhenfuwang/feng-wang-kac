import FengWangKac.SharpCrossFarColumn

/-! # The integrated far field costs the square root of the entropy -/

noncomputable section
open MeasureTheory Real
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Cross
open DualFlux

variable {N r : ℕ} {l L G H p M B D I c Q d : ℝ} {f g s : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {φ : Velocity → Velocity}

def mixedCost (d G l L c Q : ℝ) := columnCost d G c Q * √(bracketCost l L 3)

theorem columnCost_nonneg (hd : 0 < d) (hG : 0 ≤ G) (c Q : ℝ) :
    0 ≤ columnCost d G c Q := by
  unfold columnCost Balance.varCost kernelCost
  positivity

theorem far_integral (h : Frame l L G H p M r f P R A)
    (t : Observable P f g (First.phi g f) D)
    (hg : ContDiff ℝ 1 g) (hf : ContDiff ℝ 1 f) (hd : 0 < d)
    (hc : 0 < c) (ht : Common.Tail (g+f) c Q) :
    let φ := First.phi g f
    Integrable (farTerm d f (g+f) φ) ∧
    |∫ z, farTerm d f (g+f) φ z| ≤ mixedCost d G l L c Q * √(First.entropy g f) * √D := by
  intro φ
  have hm := (hg.continuous.add hf.continuous).measurable
  have hu (w) : 0 ≤ (g+f) w := add_nonneg (t.pos w) (h.profile.pos w).le
  have hi := weighted_norm_int hm hu t.cont t.cost_int
    (tail_moment ht hc hm hu (by decide : 0 < 3)).1
  obtain ⟨hj,hb⟩ := Balance.metric_mean h t
  rw [Balance.integrable_law_iff] at hj
  rw [PositiveDensity.integral_law] at hb
  have hk : Integrable (farTerm d f (g+f) φ) (volume.prod volume) :=
    farTerm_int hd (fun v => (h.profile.pos v).le) hu hf.continuous.measurable hm t.cont hi hj
  refine ⟨hk,?_⟩
  let C := columnCost d G c Q * √(First.entropy g f)
  have hC : 0 ≤ C :=
    mul_nonneg (columnCost_nonneg hd h.flux.gradient_nonneg c Q) (sqrt_nonneg _)
  change |∫ z, farTerm d f (g+f) φ z ∂volume.prod volume| ≤ _
  rw [integral_prod _ hk,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hj.const_mul C) ?_).trans ?_
  · filter_upwards with v
    simp only [farTerm_eq,integral_mul_const,norm_mul,Real.norm_of_nonneg (h.profile.pos v).le]
    rw [← mul_assoc,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (far_column h t hg hf hd hc ht hi v (φ v))
      (h.profile.pos v).le
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hb hC).trans_eq (by unfold mixedCost C; ring)

end FengWangKac.Sharp.Cross
