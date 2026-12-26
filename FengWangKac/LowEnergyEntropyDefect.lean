import FengWangKac.LowEnergyEntropyTime
import FengWangKac.ClassicalEstimates

/-!
# Separate integrability of the defect in Lemma 3.4

The logarithmic test and the mean-field defect differ by a bounded
observable on the low-energy set. Its quadratic part is measurable
even at collisions. The time derivative is evaluated only in positive
time. These facts give time integrability of the defect independently
of the cancellation with relative dissipation.
-/

noncomputable section
open MeasureTheory Real Set
open scoped InnerProductSpace

namespace FengWangKac

variable {N : ℕ} {K G H : ℝ} {f : Velocity → ℝ}

theorem SpatialEntropyData.components {g : Configuration N → ℝ}
    {P : Configuration N → Configuration N} (h : SpatialEntropyData g f P)
    (hp : ∀ v, 0 < f v) (hg : Integrable g) (hs : Function.support g ⊆ lowEnergy K N) :
    Integrable (dissipationDensity g P) ∧
    Integrable (fun V => meanFieldDefect f V * g V) ∧ Integrable (logTestDensity f g) := by
  obtain ⟨_,_,hb⟩ := h.bounds
  obtain ⟨hr,hz⟩ := h.score.remainder_zero hs h.log_regular hb h.directed
  obtain ⟨hv,ht⟩ := spatial_integrability h.score hp hg hs hb h.mean_regular h.directed
  exact ⟨(dissipation_balance hp h.absolute ht hv hr hz).1,hv,ht⟩

namespace LowEnergyEntropy

private theorem form_bound (h : FluxBounds f G H) {V : Configuration N}
    (hs : V ∈ lowEnergy K N) :
    |collisionForm V (productScore f V)| ≤ frozenConstant N K G H := by
  have hu (i : Fin N) : bracket (V i) ^ 2 ≤ K * N :=
    (Finset.single_le_sum (f := fun k => bracket (V k) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hs
  have hg := h.gradient_nonneg
  have hh := h.hessian_nonneg
  simp only [frozenConstant, collisionForm, abs_div, Nat.abs_cast, Finset.filter_lt_eq_Ioi]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  rw [pairCost, real_inner_comm]
  refine (h.pair_energy_le (V i) (V j)).trans ?_
  refine (div_le_self (by positivity) ((bracket_ge_one _).trans
    (le_add_of_nonneg_right (bracket_pos _).le))).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hu i) (hu j) (sq_nonneg _)
    ((sq_nonneg _).trans (hu i))) (by positivity)

variable {a : InitialBounds} {b : LandauBounds} {u : ℝ → Velocity → ℝ}
  {F : ℝ → Configuration N → ℝ} {P : ℝ → Configuration N → Configuration N}
  {l U C : ℝ}

private def adjustment (u : ℝ → Velocity → ℝ) (s : ℝ) (V : Configuration N) :=
  collisionForm V (productScore (u s) V) -
    2 * testTimeDerivative (fun r => logTensor (u r)) s V

private theorem adjustment_integral (hu : ClassicalInputs a b u)
    (hs : ∀ t, Function.support (F t) ⊆ lowEnergy K N) (hF : IsWeakKacSolution F)
    {s : ℝ} (ht : 0 < s) (hd : SpatialEntropyData (F s) (u s) (P s)) :
    integratedDefect (u s) (F s) =
      (∫ V, logTestDensity (u s) (F s) V) + (∫ V, adjustment u s V * F s V) / N := by
  have he (V : Configuration N) : testTimeDerivative (fun r => logTensor (u r)) s V =
      ∑ i, meanDefect (u s) (V i) :=
    ((hu.divergence s ht).log_tensor ht ((hu.space s ht).differentiable (by norm_num))
      hu.pos (hd.mean_regular.differentiable le_rfl) V).deriv
  obtain ⟨_,hv,hb⟩ := hd.components (hu.pos s ht.le) (hF.integrable ht.le) (hs s)
  rw [integratedDefect,← sub_eq_iff_eq_add',← integral_sub hv hb,← integral_div]
  apply integral_congr_ae
  filter_upwards with V
  rw [adjustment, he, logTestDensity, meanFieldDefect_logTensor (hu.pos s ht.le)]
  ring

private theorem adjustment_continuous (hu : ClassicalInputs a b u) (V : Configuration N) :
    ContinuousOn (fun s => adjustment u s V) (Ioi 0) := by
  refine ContinuousOn.sub ?_ (continuousOn_const.mul
    (continuousOn_logTensor_rate hu.smooth hu.pos V))
  apply ContinuousOn.div_const
  refine continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ => ?_
  have hc := continuousOn_logGradient hu.smooth hu.pos
  have hd := (hc (V i)).sub (hc (V j))
  exact hd.inner (continuousOn_const.smul
    (hd.sub (((continuousOn_const.inner (𝕜 := ℝ) hd).div_const _).smul continuousOn_const)))

private theorem adjustment_measurable (hu : ClassicalInputs a b u) (s : ℝ) (hs : 0 < s) :
    Measurable (adjustment (N := N) u s) := by
  have hg : Continuous (productScore (N := N) (u s)) :=
    continuous_pi fun i => (hu.flux s hs).diff.continuous.comp (continuous_apply i)
  exact (measurable_collisionForm.comp (measurable_id.prodMk hg.measurable)).sub
    (measurable_const.mul (smooth_logTensor_rate hu.smooth hu.pos hs).continuous.measurable)

theorem defect_integrable (hu : ClassicalInputs a b u)
    (hl : 0 < l) (hU : 0 < U) (hp : ∀ t, 0 ≤ t → GaussianProfile l U (u t))
    (hs : ∀ t, Function.support (F t) ⊆ lowEnergy K N) (hF : IsWeakKacSolution F)
    (hC : ∀ t, 0 ≤ t → ∀ᵐ V ∂volume, F t V ≤ C)
    (htest : LogTensorTestLaw F u)
    (hd : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), SpatialEntropyData (F t) (u t) (P t))
    {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) :
    IntervalIntegrable (fun s => integratedDefect (u s) (F s)) volume r t := by
  let D := meanDefectScale b.G b.H (U * exp (l / 3) / (l / 3)) (2 * (l / 3))
  have hD : 0 ≤ D := abs_nonneg _
  have hb (s : ℝ) (h : 0 < s) (V : Configuration N) (hV : V ∈ lowEnergy K N) :
      |adjustment u s V| ≤ frozenConstant N K b.G b.H + 2 * (D * (K * N)) := by
    refine (abs_sub _ _).trans (add_le_add (form_bound (hu.flux s h) hV) ?_)
    rw [abs_mul,abs_of_pos zero_lt_two]
    exact mul_le_mul_of_nonneg_left
      ((logTensor_rate_bound hu.smooth hl hU hp hu.flux hu.divergence s h V).trans
        (mul_le_mul_of_nonneg_left hV hD)) zero_le_two
  have ha := hF.intervalIntegrable_observable (lowEnergy_isCompact K N)
    (fun t _ => hs t) hC (adjustment_measurable hu) (adjustment_continuous hu) hb hr hrt
  have hlaw := (htest.time_integrable r hr).symm.trans (htest.time_integrable t (hr.trans hrt))
  apply (hlaw.add (ha.div_const (N:ℝ))).congr_ae
  rw [uIoc_of_le hrt]
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae_restrict_of_subset
      (show Ioc r t ⊆ Ioi (0:ℝ) from fun _ h => hr.trans_lt h.1) hd] with s h h'
  exact (adjustment_integral hu hs hF (hr.trans_lt h.1) h').symm

end LowEnergyEntropy

end FengWangKac
