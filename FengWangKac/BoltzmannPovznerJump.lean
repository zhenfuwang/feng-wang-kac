import FengWangKac.BoltzmannPovznerScalar
import FengWangKac.BoltzmannPovznerGeometry

/-! # The change in the truncated logarithmic moment of a pair -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {x y z w U R L δ γ : ℝ} {p : Pair} {σ : Direction} {b : Angular} {n : ℕ}

def psiPair (R : ℝ) (p : Pair) := psi R (‖p.1‖^2) + psi R (‖p.2‖^2)
def psiJump (R : ℝ) (p : Pair) (σ : Direction) := psiPair R (outgoing p σ) - psiPair R p

theorem measurable_psi (R : ℝ) : Measurable (psi R) := by
  unfold psi
  exact measurable_id.mul (measurable_const.max (measurable_id.div_const _).log)

theorem measurable_psiPair (R : ℝ) : Measurable (psiPair R) :=
  ((measurable_psi R).comp (measurable_fst.norm.pow_const 2)).add
    ((measurable_psi R).comp (measurable_snd.norm.pow_const 2))

theorem measurable_psiJump (R : ℝ) (p : Pair) : Measurable (psiJump R p) :=
  ((measurable_psiPair R).comp (continuous_outgoing.measurable.comp
    (measurable_const.prodMk measurable_id))).sub measurable_const

theorem psiPair_nonneg (R : ℝ) (p : Pair) : 0 ≤ psiPair R p :=
  add_nonneg (psi_nonneg R (sq_nonneg _)) (psi_nonneg R (sq_nonneg _))

theorem psiPair_zero (hR : 0 < R) (h : energy p ≤ R^2) : psiPair R p = 0 := by
  rw [psiPair,psi_zero hR (sq_nonneg _) ((le_add_of_nonneg_right (sq_nonneg _)).trans h),
    psi_zero hR (sq_nonneg _) ((le_add_of_nonneg_left (sq_nonneg _)).trans h),add_zero]

theorem psiJump_zero (hR : 0 < R) (h : energy p ≤ R^2) (σ : Direction) :
    psiJump R p σ = 0 := by
  rw [psiJump,psiPair_zero hR ((energy_outgoing p σ).trans_le h),psiPair_zero hR h,sub_zero]

theorem psiPair_deficit (hR : 0 < R) (hu : 0 < U) (p : Pair) (he : energy p = U) :
    U * log (U/R^2) - psiPair R p ≤ U := by
  have hx := shareDeficit_small hR hu (sq_nonneg ‖p.1‖)
  have hy := shareDeficit_small hR hu (sq_nonneg ‖p.2‖)
  unfold shareDeficit at hx hy
  unfold energy at he
  unfold psiPair
  linarith only [hx,hy,he,congrArg (· * log (U/R^2)) he]

theorem psiPair_product (hR : 0 < R) (hu : 2*R^2 ≤ U) (p : Pair) (he : energy p = U) :
    ‖p.1‖^2 * ‖p.2‖^2 ≤ U * (U * log (U/R^2) - psiPair R p) := by
  unfold energy at he
  have hx := shareDeficit_lower hR hu (sq_nonneg ‖p.1‖)
    (by linarith only [he,sq_nonneg ‖p.2‖])
  have hy := shareDeficit_lower hR hu (sq_nonneg ‖p.2‖)
    (by linarith only [he,sq_nonneg ‖p.1‖])
  unfold shareDeficit at hx hy
  unfold psiPair
  subst U
  linarith only [hx,hy]

theorem psiPair_diff_le (hR : 0 < R) {q : Pair} (he : energy q = energy p) :
    psiPair R q - psiPair R p ≤ energy p := by
  by_cases hu : 2*R^2 ≤ energy p
  · have hp : 0 < energy p := lt_of_lt_of_le (by positivity) hu
    have hm := (mul_nonneg (sq_nonneg _) (sq_nonneg _)).trans (psiPair_product hR hu q he)
    have hh := nonneg_of_mul_nonneg_right hm hp
    linarith only [hh,psiPair_deficit hR hp p rfl]
  have hb {x : ℝ} (hx : 0 ≤ x) (hh : x ≤ energy p) : psi R x ≤ x := by
    by_cases hs : x ≤ R^2
    · rw [psi_zero hR hx hs]
      exact hx
    have h₁ : 0 < x := (sq_nonneg R).trans_lt (not_le.mp hs)
    have h₂ : x/R^2 ≤ 2 := (div_le_iff₀ (pow_pos hR 2)).mpr (by linarith)
    exact mul_le_of_le_one_right hx (max_le zero_le_one
      ((log_le_sub_one_of_pos (div_pos h₁ (pow_pos hR 2))).trans (by linarith)))
  refine (sub_le_self _ (psiPair_nonneg _ _)).trans ?_
  exact (add_le_add (hb (sq_nonneg ‖q.1‖) ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq he))
    (hb (sq_nonneg ‖q.2‖) ((le_add_of_nonneg_left (sq_nonneg _)).trans_eq he))).trans_eq he

theorem psiJump_abs (hR : 0 < R) (p : Pair) (σ : Direction) :
    |psiJump R p σ| ≤ energy p := by
  rw [psiJump,abs_le,neg_le]
  refine ⟨?_,psiPair_diff_le hR (energy_outgoing p σ)⟩
  rw [neg_sub]
  exact (psiPair_diff_le hR (energy_outgoing p σ).symm).trans_eq (energy_outgoing p σ)

theorem psiPair_unbalanced (hR : 0 < R) (hu : 0 < energy p) :
    energy p * log (energy p/R^2) - psiPair R p ≤ 3 * √(energy p * ‖p.2‖^2) := by
  have hx := shareDeficit_small hR hu (sq_nonneg ‖p.1‖)
  have hy := shareDeficit_sqrt hR hu (sq_nonneg ‖p.2‖)
  have ht : ‖p.2‖^2 ≤ √(energy p * ‖p.2‖^2) := by
    refine (Real.le_sqrt (sq_nonneg _) (by positivity)).mpr ?_
    rw [sq (‖p.2‖^2)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)
  unfold shareDeficit at hx hy
  unfold psiPair
  unfold energy at *
  linarith only [hx,hy,ht]

theorem psiJump_high (hR : 0 < R) (hu : 2*R^2 ≤ energy p) (σ : Direction) :
    psiJump R p σ ≤ 6 * √(energy p * ‖p.2‖^2) - energy p / 4 * (1 - cosine p σ ^ 2) := by
  have hp : 0 < energy p := lt_of_lt_of_le (by positivity) hu
  have ht := (outgoing_product p σ).trans (psiPair_product hR hu _ (energy_outgoing p σ))
  apply le_of_mul_le_mul_left _ hp
  unfold psiJump
  linarith only [ht,mul_le_mul_of_nonneg_left (psiPair_unbalanced hR hp) hp.le]

end FengWangKac.Boltzmann
