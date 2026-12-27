import FengWangKac.SharpCrossTest
import FengWangKac.ParticleFisherTest

/-!
# Transfer of the particle Fisher bound to the first velocity

Only the other labels are cut off. The first-coordinate divergence
therefore produces no derivative of the cutoff.
-/

noncomputable section
open Real MeasureTheory Filter Metric
open scoped ContDiff Topology
namespace FengWangKac.Sharp.Cross
open First

variable {n : ℕ} {P : Configuration n → ℝ} {g : Velocity → ℝ} {I : ℝ}
  {X : Velocity → Velocity}

def other (i : Fin n) (V : Configuration n) := energy (Function.update V i 0)
def liftTest (m : ℕ) (i : Fin n) (X : Velocity → Velocity) (V : Configuration n) :=
  cut m (other i V) • X (V i)

theorem other_smooth (i : Fin n) : ContDiff ℝ ∞ (other i) := by
  apply contDiff_energy.comp
  refine contDiff_pi.mpr fun j => ?_
  by_cases hj : j = i
  · subst j
    simp
    exact contDiff_const
  simp only [Function.update_of_ne hj]
  exact contDiff_apply ℝ Velocity j

theorem lift_smooth (m : ℕ) (i : Fin n) (hX : ContDiff ℝ 1 X) :
    ContDiff ℝ 1 (liftTest m i X) :=
  (((cut_smooth m).comp (other_smooth i)).of_le (by simp)).smul
    (hX.comp (contDiff_apply ℝ Velocity i))

theorem lift_compact (m : ℕ) (i : Fin n) (hc : HasCompactSupport X) :
    HasCompactSupport (liftTest m i X) := by
  obtain ⟨B,hB⟩ := (show IsCompact (tsupport X) from hc).exists_bound_of_continuousOn
    continuous_id.continuousOn
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 (√((m:ℝ) + 1 + B^2))) ?_
  intro V hV
  have hv : X (V i) ≠ 0 := fun he => hV (by simp [liftTest,he])
  have hv' : other i V ≤ m + 1 := by
    by_contra! h
    have he : cut m (other i V) = 0 := smoothTransition.zero_of_nonpos (sub_nonpos.mpr h.le)
    exact hV (by simp [liftTest,he])
  have he : energy V = other i V + ‖V i‖^2 := by
    have hh := energy_update V i (V i)
    simp only [Function.update_eq_self] at hh
    simp only [other,energy_update,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,add_zero]
    exact hh
  rw [mem_closedBall,dist_zero_right]
  apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
  exact (norm_sq_le_energy V).trans (he.trans_le (add_le_add hv'
    (pow_le_pow_left₀ (norm_nonneg _) (hB (V i) (subset_tsupport X hv)) 2)))

theorem lift_div (m : ℕ) (i : Fin n) (hX : ContDiff ℝ 1 X) (V : Configuration n) :
    particleDivergence (liftTest m i X) i V = cut m (other i V) * velocityDivergence X (V i) := by
  have hh : particleDivergence (liftTest m i X) i V =
      velocityDivergence (fun v => cut m (other i V) • X v) (V i) := by
    simp only [particleDivergence,particleGradient,liftTest,other,Function.update_idem,
      Function.update_self,velocityDivergence]
  rw [hh,velocityDivergence_smul (differentiableAt_const _) (hX.differentiable le_rfl _)]
  simp [gradient]

theorem lift_limit (i : Fin n) {F : Configuration n → ℝ} (h : Integrable F) (k : ℕ) :
    Tendsto (fun m => ∫ V, cut m (other i V)^k * F V) atTop (𝓝 (∫ V, F V)) := by
  refine tendsto_integral_of_dominated_convergence (fun V => ‖F V‖) (fun m => ?_)
    h.norm (fun m => ?_) ?_
  · exact (((cut_smooth m).continuous.comp (other_smooth i).continuous).pow k).aestronglyMeasurable.mul
      h.aestronglyMeasurable
  · filter_upwards with V
    rw [norm_mul,Real.norm_of_nonneg (pow_nonneg (cut_mem _ _).1 _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (cut_mem _ _).1 (cut_mem _ _).2)
  filter_upwards with V
  simpa using ((cut_limit (other i V)).pow k).mul_const (F V)

theorem fisher_first (hn : 1 ≤ n) (hp : ParticleFisherBound P I) (hi : Integrable P)
    (hg : g =ᵐ[volume] oneVelocity hn P) : Fisher g I := by
  intro X hX hc
  let i := firstIndex hn
  have hu := (div_compact hc).exists_bound_of_continuous (div_cont hX)
  have hv : Continuous (fun v => ‖X v‖^2) := hX.continuous.norm.pow _
  have ht := (hc.comp_left (g := fun v => ‖v‖^2) (by simp)).exists_bound_of_continuous hv
  have hj : Integrable (fun V => velocityDivergence X (V i) * P V) :=
    hi.bdd_mul ((div_cont hX).comp (continuous_apply i)).aestronglyMeasurable
      ⟨_,fun V => hu.choose_spec (V i)⟩
  have hk : Integrable (fun V => ‖X (V i)‖^2 * P V) :=
    hi.bdd_mul (hv.comp (continuous_apply i)).aestronglyMeasurable
      ⟨_,fun V => ht.choose_spec (V i)⟩
  have he {u : Velocity → ℝ} (h : Integrable (fun V => u (V i) * P V)) :
      (∫ v, u v * g v) = ∫ V, u (V i) * P V := by
    refine Eq.trans (integral_congr_ae ?_) (oneVelocity_test hn h)
    filter_upwards [hg] with v hv
    rw [hv]
  rw [he hj,he hk]
  refine le_of_tendsto_of_tendsto' (lift_limit i hj 1).abs
    ((lift_limit i hk 2).sqrt.const_mul I) fun m => ?_
  have hh := hp i _ (lift_smooth m i hX) (lift_compact m i hc)
  simp only [lift_div m i hX,liftTest,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_assoc] at hh
  simpa only [pow_one] using hh

end FengWangKac.Sharp.Cross
