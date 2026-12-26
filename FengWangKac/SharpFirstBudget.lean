import FengWangKac.SharpFirstLocalized
import FengWangKac.SharpTailFisherCost

/-!
# Global domination of the frozen score integral

The energy sublevel in the pointwise estimate may depend on the
configuration. Its quadratic cost has constant mean by conservation
of the energy law. The remaining cost is the absolute dissipation.
-/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped Topology ContDiff
namespace FengWangKac.Sharp.First

variable {n : ℕ} {F : Configuration n → ℝ} {A : Configuration n → Configuration n}
    {f : Velocity → ℝ} {G H l L : ℝ}

def energyCost (n : ℕ) (G H x : ℝ) := frozenConstant n ((1+x)/n) G H

theorem energyCost_eq (n : ℕ) (G H x : ℝ) :
    energyCost n G H x = frozenConstant n (1/n) G H * (1+x)^2 := by
  unfold energyCost frozenConstant
  conv_rhs => rw [div_mul_eq_mul_div]
  refine congrArg (fun r : ℝ => r / n) ?_
  simp only [sum_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem energyCost_integrable (hn : 0 < n) (hl : 0 < l) (hL : 0 < L)
    (he : PowerEnvelope l L F) (G H : ℝ) :
    Integrable (fun V => energyCost n G H (energy V) * F V) := by
  have h := he.weighted_integrable he hl hL hn le_rfl (powerMax_gt_one hl hL).le
  refine (h.const_mul (frozenConstant n (1/n) G H)).congr ?_
  filter_upwards [he.power_one F] with V hv
  rw [hv,energyCost_eq,mul_assoc]

def budget (F : Configuration n → ℝ) (A : Configuration n → Configuration n)
    (G H : ℝ) (V : Configuration n) :=
  (n:ℝ) * dissipationDensity F A V + energyCost n G H (energy V) * F V

theorem budget_bound (hn : 0 < n) (A : Configuration n → Configuration n)
    (hF : 0 ≤ᵐ[volume] F) (hb : FluxBounds f G H) :
    ∀ᵐ V ∂volume, ‖frozenPairing f V (A V) * F V‖ ≤ budget F A G H V := by
  filter_upwards [hF] with V hv
  have hk : V ∈ lowEnergy ((1+energy V)/n) n := by
    change energy V ≤ (1+energy V)/n*n
    rw [div_mul_cancel₀ _ (by positivity)]
    linarith
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hv]
  refine (mul_le_mul_of_nonneg_right (hb.frozenPairing_le hk (A V)) hv).trans_eq ?_
  rw [budget,dissipationDensity,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),add_mul]
  rfl

theorem cut_dominated {X : Configuration n → ℝ} (hi : Integrable X) :
    (∀ m, Integrable (fun V => cut m (energy V) * X V)) ∧
    Tendsto (fun m => ∫ V, cut m (energy V) * X V) atTop (𝓝 (∫ V, X V)) := by
  have hm (m) : Continuous (cut m ∘ @energy n) := (cut_smooth m).continuous.comp continuous_energy
  have hu (m : ℕ) (V : Configuration n) : ‖cut m (energy V)‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (cut_mem _ _).1]
    exact (cut_mem _ _).2
  have hw (m) : Integrable (fun V => cut m (energy V) * X V) :=
    hi.bdd_mul (hm m).aestronglyMeasurable ⟨1,hu m⟩
  refine ⟨hw,tendsto_integral_of_dominated_convergence (fun V => ‖X V‖)
    (fun m => (hw m).aestronglyMeasurable) hi.norm (fun m => ?_) ?_⟩
  · filter_upwards with V
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hu m V)
  · filter_upwards with V
    simpa using (cut_limit (energy V)).mul_const (X V)

theorem frozen_integrable (hn : 0 < n) (ha : HasWeakScore F A) (hi : Integrable F)
    (hF : 0 ≤ᵐ[volume] F) (hp : ∀ v, 0 < f v) (hc : ContDiff ℝ 1 (logGradient f))
    (hb : FluxBounds f G H) (hs : ContDiff ℝ ∞ (logTensor (N := n) f))
    (hy : Integrable (budget F A G H)) :
    Integrable (fun V => frozenPairing f V (A V) * F V) := by
  refine hy.mono' ?_ (budget_bound hn A hF hb)
  apply aestronglyMeasurable_of_tendsto_ae atTop
    (fun m => (localized_frozen hn ha hi hF hp hc hb hs m).1.aestronglyMeasurable)
  filter_upwards with V
  simpa using (cut_limit (energy V)).mul_const (frozenPairing f V (A V) * F V)

end FengWangKac.Sharp.First
