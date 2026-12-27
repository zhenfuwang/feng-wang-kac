import FengWangKac.BoltzmannPairMean
import FengWangKac.BoltzmannAdditiveDouble
import Mathlib.Analysis.Convex.Integral

/-! # The additive exponential estimate of Section 5 -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
variable {G : Set (Fin n → α)} {H : α × α → ℝ} {g : α → ℝ}

theorem exp_abs_integral {u : α → ℝ} (ht : 0 ≤ t) (hu : Integrable u μ)
    (hi : Integrable (fun y => exp (t * |u y|)) μ) :
    exp (t * |∫ y, u y ∂μ|) ≤ ∫ y, exp (t * |u y|) ∂μ := by
  refine (exp_le_exp.mpr (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs ht)).trans ?_
  rw [← integral_const_mul]
  exact convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun _ => Set.mem_univ _) (hu.abs.const_mul t) hi

theorem Centered.symmetrize (hc : Centered μ H) (hi : Integrable H (μ.prod μ))
    (ht : 0 ≤ t) (hu : Integrable (fun z => exp (t * |doubleStat N H z|)) (doubleLaw μ n)) :
    Integrable (fun x => exp (t * |stat N H x|)) (law μ n) ∧
    (∫ x, exp (t * |stat N H x|) ∂law μ n) ≤
      ∫ z, exp (t * |doubleStat N H z|) ∂doubleLaw μ n := by
  have hh : ∀ᵐ x ∂law μ n, exp (t * |stat N H x|) ≤
      ∫ y, exp (t * |doubleStat N H (x,y)|) ∂law μ n := by
    filter_upwards [hc.double_mean hi n N,hu.prod_right_ae] with x hx h
    rw [← hx.2]
    exact exp_abs_integral ht hx.1 h
  have hm : Measurable (fun x : Fin n → α => exp (t * |stat N H x|)) := by
    have := hc.stat_meas (N := N) (n := n)
    fun_prop
  have hv := hu.integral_prod_left.mono' hm.aestronglyMeasurable
    (hh.mono fun _ h => (Real.norm_of_nonneg (exp_pos _).le).le.trans h)
  exact ⟨hv,(integral_mono_ae hv hu.integral_prod_left hh).trans_eq (integral_prod _ hu).symm⟩

/-- An explicit positive scale depending only on the two exponential moment
parameters. Nonnegative weights suffice. -/
theorem additive (hc : Centered μ H) (hN : 2 ≤ N) (h : ExpWeight μ g a A)
    (hb : ∀ x y, |H (x,y)| ≤ g x + g y) :
    let f := fun x : Fin N → α => exp (additiveScale a A * |stat N H x|)
    0 < additiveScale a A ∧ Integrable f (law μ N) ∧
      (∫ x, f x ∂law μ N) ≤ 2 * exp (1/2) := by
  have hi : Integrable H (μ.prod μ) := by
    have hh := (h.integrable.comp_fst (ν := μ)).add (h.integrable.comp_snd (μ := μ))
    exact hh.mono' hc.measurable.aestronglyMeasurable (ae_of_all _ fun z =>
      (Real.norm_eq_abs _).le.trans (hb z.1 z.2))
  have ht := additiveScale_pos h.pos h.bound_nonneg
  obtain ⟨hu,he⟩ := additive_double hc hN h hb
  obtain ⟨hv,hv'⟩ := hc.symmetrize hi ht.le hu
  exact ⟨ht,hv,hv'.trans he⟩

end FengWangKac.Boltzmann.Sums
