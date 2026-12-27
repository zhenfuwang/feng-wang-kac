import FengWangKac.SharpDifferenceScore
import FengWangKac.SharpCommonTaylor

/-! # A Lipschitz bound for a small positive power of the sum density -/

noncomputable section
open MeasureTheory Real Finset Metric
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Difference
open Higher HigherBernstein Bernstein Common

variable {l L G H c Q A B C h η : ℝ} {q m n : ℕ}
  {u s f g : Velocity → ℝ} {φ : Velocity → Velocity} {v w z : Velocity}

variable {X R E : ℝ}

theorem root_lipschitz (hl : 0 < l) (hL : 0 < L) (G H : ℝ) (hc : 0 < c)
    (hQ : 0 < Q) (hq : 0 < q) :
    ∃ C ≥ (1:ℝ), ∀ (x : Sample l L G H c Q) (X : ℝ), 1 ≤ X → x.now.h⁻¹ ≤ X^q →
      ∀ v w, |root x.sum q v - root x.sum q w| ≤ C * X / x.now.h * ‖v-w‖ := by
  choose D _ hd using fun i => (log_jet hl hL G H hc hQ i).pointwise hl hL hc hQ hq
  obtain ⟨A,hA⟩ := (Set.finite_range D).bddAbove
  let B := max 1 A
  have hB : 1 ≤ B := le_max_left _ _
  refine ⟨3*B,by linarith,fun x X hX hx v w => ?_⟩
  have hp := x.now.small
  have hX' := zero_lt_one.trans_le hX
  have hB' := zero_lt_one.trans_le hB
  have hr (z : Velocity) (_ : z ∈ Set.univ) : ‖fderiv ℝ (root x.sum q) z‖ ≤ 3*B*X/x.now.h := by
    rw [mul_assoc, mul_div_assoc]
    apply operator_bound (by positivity)
    intro i
    change |partialD [i] (root x.sum q) z| ≤ _
    rw [root_deriv x.sum_smooth x.positive,abs_mul,abs_of_pos (root_pos _ _ _),abs_div,
      abs_of_pos (by positivity : 0 < 4*(q:ℝ))]
    have ht : (1:ℝ) ≤ q := by exact_mod_cast hq
    apply le_trans (mul_le_mul_of_nonneg_left
      (div_le_self (abs_nonneg _) (by linarith : (1:ℝ) ≤ 4*q)) (root_pos _ _ _).le)
    rw [le_div_iff₀ hp,mul_assoc,mul_comm _ x.now.h]
    have ha := hd i x X hX hx z
    rw [pow_one] at ha
    exact ha.trans (mul_le_mul_of_nonneg_right
      ((hA (Set.mem_range_self i)).trans (le_max_right 1 A)) hX'.le)
  have hu := (root_smooth x.sum_smooth x.positive q).differentiable (by simp)
  rw [← Real.norm_eq_abs]
  exact (convex_univ (𝕜 := ℝ) (E := Velocity)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hu z) hr (Set.mem_univ w) (Set.mem_univ v)

end FengWangKac.Sharp.Difference
