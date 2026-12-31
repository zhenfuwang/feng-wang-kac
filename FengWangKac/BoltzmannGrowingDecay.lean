import FengWangKac.BoltzmannGrowingBound
import FengWangKac.BoltzmannRestartSmall

/-! # Absorbing any fixed power saving in the squared kernel bound -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped ENNReal Topology InnerProductSpace symmDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.Restart.Growing
open Sums Sharp Sharp.Rosenthal Sharp.Ghost Sample

variable {α : Type*} {n N k : ℕ} {H G : α × α → ℝ} {f : α → ℝ}
variable {i j : Fin n} {A B C K d r t s v w x y z a b : ℝ}

variable [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

/-- Any positive power dominates the logarithmic scale of the restart. -/
theorem size_power (ha : 0 < a) :
    Tendsto (fun n => (logSize n:ℝ) / (n:ℝ)^a) atTop (𝓝 0) := by
  have hr : (0:ℝ) < a/4 := by positivity
  have ht := (tendsto_rpow_neg_atTop hr).add (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero
  have h := ((ht.comp (tendsto_natCast_atTop_atTop (R := ℝ))).pow 4)
  norm_num at h
  have he : Tendsto (fun n : ℕ => (1+log (n:ℝ))^4 / (n:ℝ)^a) atTop (𝓝 0) := by
    refine h.congr (fun n => ?_)
    change ((n:ℝ)^(-(a/4:ℝ)) + log n/(n:ℝ)^(a/4:ℝ))^4 = _
    rw [Real.rpow_neg (Nat.cast_nonneg _),← one_div,← add_div,div_pow,
      ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    push_cast
    ring_nf
  have hl := he.add (((tendsto_rpow_atTop ha).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop)
  rw [add_zero] at hl
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) hl
  change _ ≤ _ / (n:ℝ)^a + ((n:ℝ)^a)⁻¹
  rw [← one_div,← add_div]
  exact div_le_div_of_nonneg_right (Nat.ceil_lt_add_one (by positivity :
    (0:ℝ) ≤ (1 + log (n:ℝ))^4)).le (by positivity)

theorem fast_power (ha : 0 < a) (hd : 0 < d) :
    Fast logSize (fun n => exp (-d * (n:ℝ)^a)) := by
  intro k _
  have h := ((tendsto_rpow_atTop ha).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop_of_neg
    (neg_lt_zero.mpr (half_pos hd))
  have hu := (size_power ha).const_mul ((k:ℝ) * log 2)
  rw [mul_zero] at hu
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ (tendsto_exp_atBot.comp h)
  filter_upwards [hu.eventually (gt_mem_nhds (half_pos hd)),eventually_gt_atTop 0]
    with n hn hn'
  change _ ≤ exp (-(d/2) * (n:ℝ)^a)
  have h₂ : exp ((k*logSize n : ℕ) * log 2) = 2^(k*logSize n) := by
    rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2)]
  rw [← h₂,← exp_add,exp_le_exp]
  rw [← mul_div_assoc] at hn
  have hn₀ := (div_lt_iff₀ (by positivity : 0 < (n:ℝ)^a)).mp hn
  push_cast
  linarith only [hn₀]

def level (a : ℝ) (n : ℕ) := (n:ℝ)^(1-a)

theorem level_pos (hn : 0 < n) (a : ℝ) : 0 < level a n := by unfold level; positivity

theorem expense_nonneg (n : ℕ) (a : ℝ) : 0 ≤ expense n (level a n) := by
  have hs := slope_pos
  unfold expense centeredCost level
  positivity

theorem fast_expense (ha : 0 < a) : Fast logSize (fun n => expense n (level a n)) := by
  have hs := slope_pos
  have h₁ := (fast_power ha (mul_pos hs (by norm_num : (0:ℝ) < 8))).scale
    (Sample.slope⁻¹ * (2 * exp (1/2)))
  have h₂ := fast_power ha (by norm_num : (0:ℝ) < 5)
  have h₃ := (h₁.add h₂).grow (w₀ := fun n => level a n*n)
    (by intro n; positivity) (by
      intro n hn
      have he : (1:ℝ) ≤ n := by exact_mod_cast hn
      refine ⟨mul_nonneg (level_pos hn a).le (by positivity),?_⟩
      rw [sq]
      exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le he
        (sub_le_self 1 ha.le)).trans_eq (Real.rpow_one _)) (by positivity))
  apply h₃.mono
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine ⟨expense_nonneg n a, le_of_eq ?_⟩
  have he : (n:ℝ)*(level a n)⁻¹ = (n:ℝ)^a := by
    unfold level
    rw [← Real.rpow_neg (Nat.cast_nonneg _),mul_comm,← Real.rpow_add_one (by positivity : (n:ℝ) ≠ 0)]
    ring_nf
  simp only [expense,centeredCost,he,neg_mul,mul_assoc]
  ring

end Continuation.Fluctuation.Restart.Growing
end FengWangKac.Boltzmann
