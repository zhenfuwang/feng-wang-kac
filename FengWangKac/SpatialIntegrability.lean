import FengWangKac.WeakBalance

/-!
# Integrability of the weak entropy calculation on the low-energy region

The logarithmic reference scores have a bounded collision form on each
energy sublevel. Together with the directed pair integrals this controls
both the generator test and the full defect.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace

namespace FengWangKac

variable {N : ℕ} {K G H : ℝ} {f : Velocity → ℝ} {F : Configuration N → ℝ}
  {P : Configuration N → Configuration N}

theorem integrable_productScore_pairCost (h : FluxBounds f G H) (hF : Integrable F)
    (hs : Function.support F ⊆ lowEnergy K N) (i j : Fin N) :
    Integrable (fun V => pairCost V (productScore f V) i j * F V) := by
  let b (V : Configuration N) := 4 * G * (3 * G + 5 * H) *
    (bracket (V i) ^ 2 * bracket (V j) ^ 2) / (bracket (V i) + bracket (V j))
  have hb : Continuous b := by
    have hi : Continuous (fun V : Configuration N => bracket (V i)) := by
      unfold bracket
      fun_prop
    have hj : Continuous (fun V : Configuration N => bracket (V j)) := by
      unfold bracket
      fun_prop
    exact (continuous_const.mul ((hi.pow 2).mul (hj.pow 2))).div (hi.add hj)
      fun V => (add_pos (bracket_pos _) (bracket_pos _)).ne'
  have hmeas : Measurable (fun V => pairCost V (productScore f V) i j) := by
    have hg := h.diff.continuous
    have hd : Continuous (fun V : Configuration N => logGradient f (V i) - logGradient f (V j)) :=
      (hg.comp (continuous_apply i)).sub (hg.comp (continuous_apply j))
    have hin : Continuous (fun p : Velocity × Velocity => ⟪p.1, p.2⟫_ℝ) :=
      continuous_fst.inner continuous_snd
    exact hin.measurable.comp (hd.measurable.prodMk (measurable_particleFlux hg i j))
  apply (integrable_mul_lowEnergy hF hs hb).mono
    (hmeas.aestronglyMeasurable.mul hF.aestronglyMeasurable)
  filter_upwards with V
  rw [Pi.mul_apply, norm_mul, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  apply le_trans _ (le_abs_self (b V))
  rw [pairCost, real_inner_comm]
  exact h.pair_energy_le _ _

theorem integrable_productScore_form (h : FluxBounds f G H) (hF : Integrable F)
    (hs : Function.support F ⊆ lowEnergy K N) :
    Integrable (fun V => collisionForm V (productScore f V) * F V) := by
  simp only [collisionForm, div_mul_eq_mul_div, sum_mul]
  refine Integrable.div_const (integrable_finset_sum _ (fun i _ => ?_)) _
  exact integrable_finset_sum _ fun j _ => integrable_productScore_pairCost h hF hs i j

theorem spatial_integrability (hP : HasWeakRelativeScore F f P) (hp : ∀ v, 0 < f v)
    (hF : Integrable F) (hs : Function.support F ⊆ lowEnergy K N)
    (h : FluxBounds f G H) (hJ : ContDiff ℝ 1 (meanFlux f))
    (hd : ∀ i j : Fin N, i ≠ j → Integrable (fun V => directedDefect f (V i) (V j) * F V)) :
    Integrable (fun V => meanFieldDefect f V * F V) ∧ Integrable (logTestDensity f F) := by
  have hm : Integrable (fun V => (∑ i, meanDefect f (V i)) * F V) := by
    simp only [sum_mul]
    exact integrable_finset_sum _ fun i _ => (hP.mean hF hs h.diff.continuous hJ i).1
  have hi : Integrable (fun V => (∑ i, ∑ j ∈ Ioi i, pairDefect f (V i) (V j)) * F V) := by
    simp only [sum_mul, pairDefect, add_mul]
    refine integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j hj => ?_
    have hij := (mem_Ioi.mp hj).ne
    exact (hd i j hij).add (hd j i hij.symm)
  have hv : Integrable (fun V => meanFieldDefect f V * F V) := by
    simp only [meanFieldDefect, sub_mul, div_mul_eq_mul_div]
    exact (hi.div_const _).sub (hm.div_const _)
  have hcost := integrable_productScore_form h hF hs
  refine ⟨hv, (hv.add ((((hm.const_mul 2).sub hcost).div_const (N : ℝ)))).congr ?_⟩
  filter_upwards with V
  simp only [Pi.add_apply, Pi.sub_apply, logTestDensity, meanFieldDefect_logTensor hp]
  ring

end FengWangKac
