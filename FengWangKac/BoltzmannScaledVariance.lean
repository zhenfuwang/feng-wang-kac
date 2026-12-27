import FengWangKac.BoltzmannRandomScale
import FengWangKac.BoltzmannDoubleStat

/-! # A conditional comparison after division by the random scale -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
variable {G : Set (Fin n → α)} {H : α × α → ℝ} {g : α → ℝ}

def normalizedError (N : ℕ) (μ : Measure α) (H : α × α → ℝ) (A : ℝ)
    (z : Copies n α) :=
  (doubleStat N H z - stat N H z.1) / √(varianceScale N A (rowEnergy μ H z.1))

theorem Centered.scaled_variance (hc : Centered μ H) (hN : 2 ≤ N) (hn : n ≤ N)
    (hi : MemLp H 2 (μ.prod μ)) (ha : (∫ z, H z ^ 2 ∂μ.prod μ) ≤ A)
    (hb : ∀ x ∈ G, ∑ i, rowSquare μ H (x i) ≤ A*N) :
    ∀ᵐ x ∂law μ n, x ∈ G →
    Integrable (fun y => normalizedError N μ H A (x,y)^2) (law μ n) ∧
    (∫ y, normalizedError N μ H A (x,y)^2 ∂law μ n) ≤ 1 := by
  have hA := (integral_nonneg (μ := μ.prod μ) (fun z => sq_nonneg (H z))).trans ha
  obtain ⟨hu,hu'⟩ := hc.pair_variance hi ha n
  have hU := (memLp_two_iff_integrable_sq hc.pairSum_meas.aestronglyMeasurable).mpr hu
  filter_upwards [hc.sample_rows hi n] with x hx
  intro h
  obtain ⟨hv,hv'⟩ := mixed_variance hx.1 hx.2 (hb x h)
  have hm : Measurable (mixed H x) := by
    have hm' := hc.measurable
    unfold mixed mixedRow rowSum
    fun_prop
  have hV := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hv
  have hK := varianceScale_pos hA (rowEnergy_nonneg μ H x) N
  simp only [normalizedError,hc.doubleStat_eq,add_sub_cancel_left,div_pow,
    Real.sq_sqrt hK.le,mul_pow]
  refine ⟨(((hU.sub hV).integrable_sq.const_mul _).div_const _),?_⟩
  rw [integral_div,integral_const_mul,div_le_iff₀ hK,one_mul]
  refine le_trans ?_ (varianceScale_bound hN hn hA (rowEnergy_nonneg μ H x))
  exact mul_le_mul_of_nonneg_left ((square_sub hU hV).trans
    (mul_le_mul_of_nonneg_left (add_le_add hu' hv') (by norm_num))) (sq_nonneg _)

theorem scaled_close {x y : ℝ} (hK : 0 < B) (ht : 0 ≤ t)
    (hb : ((y-x) / √B)^2 ≤ 4*1) :
    exp (t*|x| - 2*t*√B) ≤ 1 * exp (t*|y|) := by
  have hh : |(y-x) / √B| ≤ 2 := by
    nlinarith only [hb,sq_abs ((y-x)/√B)]
  rw [abs_div,abs_of_pos (Real.sqrt_pos.mpr hK),div_le_iff₀ (Real.sqrt_pos.mpr hK)] at hh
  rw [one_mul,exp_le_exp]
  have hx : |x| ≤ |y| + |y-x| := by simpa using abs_sub y (y-x)
  linarith only [mul_le_mul_of_nonneg_left (hx.trans (add_le_add le_rfl hh)) ht]

end FengWangKac.Boltzmann.Sums
