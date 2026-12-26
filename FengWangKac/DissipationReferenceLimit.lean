import FengWangKac.FrozenBound
import FengWangKac.IMSDissipation
import FengWangKac.ScoreReference

/-!
# Stability of relative dissipation under a change of reference

The absolute score is fixed. The singularity at a collision is harmless
because the configuration stays fixed in the limit. A common integrable
bound follows from the quadratic form of the absolute score and a
uniform bound on the reference form on the energy sublevel.
-/

noncomputable section
open MeasureTheory Filter Real
open scoped Topology InnerProductSpace

namespace FengWangKac

variable {N : ℕ} {K G H G' H' : ℝ} {f : Velocity → ℝ} {g : ℕ → Velocity → ℝ}
  {F : Configuration N → ℝ} {A : Configuration N → Configuration N}

theorem collisionForm_continuous_right (V : Configuration N) : Continuous (collisionForm V) := by
  unfold collisionForm
  apply Continuous.div_const
  refine continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => ?_
  simp only [pairCost, coulomb_quadratic]
  have h := (cross (V i - V j)).continuous_of_finiteDimensional
  exact (((h.comp ((continuous_apply i).sub (continuous_apply j))).norm).pow 2).div_const _

theorem collisionForm_sub_le (V p q : Configuration N) :
    collisionForm V (p - q) ≤ 2 * collisionForm V p + 2 * collisionForm V q := by
  simp only [collisionForm, ← mul_div_assoc, ← add_div, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => ?_) (Nat.cast_nonneg _)
  have he : (p-q) i - (p-q) j = (p i - p j) - (q i - q j) := by
    simp only [Pi.sub_apply]
    abel
  simp only [pairCost, he, coulomb_quadratic, map_sub (cross (V i - V j)) (p i - p j) (q i - q j), ← mul_div_assoc, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
  nlinarith only [sq_nonneg
    (‖cross (V i - V j) (p i - p j)‖ - ‖cross (V i - V j) (q i - q j)‖)]

theorem FluxBounds.collisionForm_product_le (h : FluxBounds f G H) {V : Configuration N}
    (hs : V ∈ lowEnergy K N) : collisionForm V (productScore f V) ≤ frozenConstant N K G H := by
  have hu (i : Fin N) : bracket (V i) ^ 2 ≤ K * N :=
    (Finset.single_le_sum (f := fun k => bracket (V k) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hs
  have hg := h.gradient_nonneg
  have hh := h.hessian_nonneg
  simp only [frozenConstant, collisionForm, Finset.filter_lt_eq_Ioi]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => ?_) (Nat.cast_nonneg _)
  rw [pairCost, real_inner_comm]
  refine (le_abs_self _).trans ((h.pair_energy_le (V i) (V j)).trans ?_)
  refine (div_le_self (by positivity) ((bracket_ge_one _).trans
    (le_add_of_nonneg_right (bracket_pos _).le))).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hu i) (hu j) (sq_nonneg _)
    ((sq_nonneg _).trans (hu i))) (by positivity)

theorem FluxBounds.shiftScore_majorant (h : FluxBounds f G H)
    (hn : ∀ᵐ V ∂volume, 0 ≤ F V) (hs : Function.support F ⊆ lowEnergy K N)
    (A : Configuration N → Configuration N) :
    ∀ᵐ V ∂volume, ‖dissipationDensity F (shiftScore f A) V‖ ≤
      2 * dissipationDensity F A V + (2 * frozenConstant N K G H) * F V / N := by
  filter_upwards [hn] with V hv
  by_cases hz : F V = 0
  · simp [dissipationDensity, hz]
  have hb := (collisionForm_sub_le V (A V) (productScore f V)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.collisionForm_product_le (hs hz)) zero_le_two))
  rw [dissipationDensity, Real.norm_of_nonneg
    (div_nonneg (mul_nonneg (collisionForm_nonneg _ _) hv) (Nat.cast_nonneg _))]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb hv)
    (Nat.cast_nonneg N)).trans_eq ?_
  unfold dissipationDensity
  ring

theorem HasWeakScore.integrable_shiftScore_dissipation (hA : HasWeakScore F A)
    (hn : ∀ᵐ V ∂volume, 0 ≤ F V) (hi : Integrable F)
    (hs : Function.support F ⊆ lowEnergy K N) (hd : Integrable (dissipationDensity F A))
    (hf : FluxBounds f G H) : Integrable (dissipationDensity F (shiftScore f A)) := by
  exact ((hd.const_mul 2).add ((hi.const_mul (2 * frozenConstant N K G H)).div_const
    (N:ℝ))).mono' ((hA.relative hi hs hf.diff.continuous).measurable_dissipation hi)
    (hf.shiftScore_majorant hn hs A)

theorem dissipationDensity_shiftScore_tendsto
    (hlim : ∀ v, Tendsto (fun n => logGradient (g n) v) atTop (𝓝 (logGradient f v)))
    (F : Configuration N → ℝ) (A : Configuration N → Configuration N) (V : Configuration N) :
    Tendsto (fun n => dissipationDensity F (shiftScore (g n) A) V) atTop
      (𝓝 (dissipationDensity F (shiftScore f A) V)) := by
  have hp : Tendsto (fun n => productScore (g n) V) atTop (𝓝 (productScore f V)) :=
    tendsto_pi_nhds.mpr fun i => hlim (V i)
  have hq : Tendsto (fun n => shiftScore (g n) A V) atTop (𝓝 (shiftScore f A V)) :=
    tendsto_const_nhds.sub hp
  exact (((collisionForm_continuous_right V).continuousAt.tendsto.comp hq).mul_const
    (F V)).div_const (N:ℝ)

theorem HasWeakScore.dissipationDensity_tendsto_L1 (hA : HasWeakScore F A)
    (hn : ∀ᵐ V ∂volume, 0 ≤ F V) (hi : Integrable F) (hs : Function.support F ⊆ lowEnergy K N)
    (hd : Integrable (dissipationDensity F A)) (hf : FluxBounds f G H)
    (hg : ∀ n, FluxBounds (g n) G' H')
    (hlim : ∀ v, Tendsto (fun n => logGradient (g n) v) atTop (𝓝 (logGradient f v))) :
    Tendsto (fun n => ∫ V, ‖dissipationDensity F (shiftScore (g n) A) V -
      dissipationDensity F (shiftScore f A) V‖) atTop (𝓝 0) := by
  have ht := hA.integrable_shiftScore_dissipation hn hi hs hd hf
  have hb := ((hd.const_mul 2).add ((hi.const_mul (2 * frozenConstant N K G' H')).div_const
    (N:ℝ))).add ht.norm
  rw [show (0 : ℝ) = ∫ _ : Configuration N, (0 : ℝ) by simp]
  refine tendsto_integral_of_dominated_convergence _ (fun n =>
    ((hA.integrable_shiftScore_dissipation hn hi hs hd (hg n)).sub ht).norm.aestronglyMeasurable)
    hb ?_ ?_
  · intro n
    filter_upwards [(hg n).shiftScore_majorant hn hs A] with V hv
    rw [norm_norm]
    exact (norm_sub_le _ _).trans (add_le_add hv le_rfl)
  · filter_upwards with V
    exact tendsto_iff_norm_sub_tendsto_zero.mp (dissipationDensity_shiftScore_tendsto hlim F A V)

/-- Convergence of relative dissipation for fixed particle density and
absolute score. No integrability of the score without its weight is used. -/
theorem HasWeakScore.dissipation_tendsto (hA : HasWeakScore F A)
    (hn : ∀ᵐ V ∂volume, 0 ≤ F V) (hi : Integrable F) (hs : Function.support F ⊆ lowEnergy K N)
    (hd : Integrable (dissipationDensity F A)) (hf : FluxBounds f G H)
    (hg : ∀ n, FluxBounds (g n) G' H')
    (hlim : ∀ v, Tendsto (fun n => logGradient (g n) v) atTop (𝓝 (logGradient f v))) :
    Tendsto (fun n => dissipation F (shiftScore (g n) A)) atTop
      (𝓝 (dissipation F (shiftScore f A))) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
      (hA.dissipationDensity_tendsto_L1 hn hi hs hd hf hg hlim))
  rw [dissipation,dissipation,← integral_sub
    (hA.integrable_shiftScore_dissipation hn hi hs hd (hg n))
    (hA.integrable_shiftScore_dissipation hn hi hs hd hf)]
  exact norm_integral_le_integral_norm _

end FengWangKac
