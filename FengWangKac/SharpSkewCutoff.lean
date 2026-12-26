import FengWangKac.SharpFirstBudget
import FengWangKac.InitialParticleFisher

/-!
# Removing the cutoff from a particle score identity

The cutoff is a translated smooth transition in the total energy.
Its radial differentiation requires only the scalar radial pairing
to be integrable, with no bound on derivatives of the test at infinity.
-/

noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Skew
open First

variable {N : ℕ} {X : Configuration N → Velocity} {P : Configuration N → ℝ}
  {A : Configuration N → Configuration N} {i : Fin N}

private theorem cut_early (m : ℕ) {r : ℝ} (hr : r ≤ m) : deriv (cut m) r = 0 := by
  have hx : cut m r = 1 := smoothTransition.one_of_one_le (by linarith : 1 ≤ (m:ℝ) + 1 - r)
  exact IsLocalMax.deriv_eq_zero (f := cut m) (a := r)
    (Eventually.of_forall fun y => (cut_mem m y).2.trans_eq hx.symm)

private theorem cut_bound : ∃ C : ℝ, ∀ (m : ℕ) (r : ℝ), ‖deriv (cut m) r‖ ≤ C := by
  have hs : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0:ℝ) 1) (hs.continuous_deriv (by simp)).continuousOn
  have h₀ := (norm_nonneg _).trans (hC 0 ⟨le_rfl,zero_le_one⟩)
  refine ⟨C,fun m r => ?_⟩
  rcases le_total r m with hm | hm
  · simpa [cut_early m hm] using h₀
  rcases le_total (m+1:ℝ) r with hr | hr
  · have he : cut m r = 0 := smoothTransition.zero_of_nonpos (sub_nonpos.mpr hr)
    have hl : IsLocalMin (cut m) r :=
      Eventually.of_forall fun y => he.trans_le (cut_mem m y).1
    simpa [hl.deriv_eq_zero] using h₀
  have hd : HasDerivAt (fun x : ℝ => (m:ℝ)+1-x) (-1) r := by
    simpa using (hasDerivAt_id' r).const_sub ((m:ℝ)+1)
  have ht := (hs.differentiable (by simp) ((m:ℝ)+1-r)).hasDerivAt.comp r hd
  change HasDerivAt (cut m) _ r at ht
  rw [ht.deriv,mul_neg_one,norm_neg]
  exact hC _ ⟨by linarith,by linarith⟩

private theorem boundary_limit {R : Configuration N → ℝ} (hi : Integrable R) :
    (∀ m, Integrable (fun V => (2 * deriv (cut m) (energy V)) * R V)) ∧
    Tendsto (fun m => ∫ V, (2 * deriv (cut m) (energy V)) * R V) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := cut_bound
  have hb (m : ℕ) : Continuous (fun V : Configuration N => 2 * deriv (cut m) (energy V)) :=
    continuous_const.mul (((cut_smooth m).continuous_deriv (by simp)).comp continuous_energy)
  have ht (m : ℕ) (V : Configuration N) : ‖2 * deriv (cut m) (energy V)‖ ≤ 2*C := by
    rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (hC _ _) zero_le_two
  have hu (m : ℕ) : Integrable (fun V => (2 * deriv (cut m) (energy V)) * R V) :=
    hi.bdd_mul (hb m).aestronglyMeasurable ⟨_,ht m⟩
  refine ⟨hu,?_⟩
  have hz : (0:ℝ) = ∫ _ : Configuration N, (0:ℝ) := by simp
  rw [hz]
  refine tendsto_integral_of_dominated_convergence (fun V => 2*C * ‖R V‖)
    (fun m => (hu m).aestronglyMeasurable) (hi.norm.const_mul _) (fun m => ?_) ?_
  · filter_upwards with V
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (ht m V) (norm_nonneg _)
  filter_upwards with V
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (energy V))]
    with m hm
  simp [cut_early m hm]

theorem ibp (hw : ∀ Y : Configuration N → Velocity, ContDiff ℝ 1 Y → HasCompactSupport Y →
    (∫ V, (particleDivergence Y i V + ⟪A V i,Y V⟫_ℝ) * P V) = 0)
    (hc : ContDiff ℝ 1 X)
    (hi : Integrable (fun V => (particleDivergence X i V + ⟪A V i,X V⟫_ℝ) * P V))
    (hr : Integrable (fun V => ⟪V i,X V⟫_ℝ * P V)) :
    (∫ V, (particleDivergence X i V + ⟪A V i,X V⟫_ℝ) * P V) = 0 := by
  obtain ⟨ib,hb⟩ := boundary_limit hr
  obtain ⟨it,ht⟩ := cut_dominated hi
  have hz := ht.add hb
  rw [add_zero] at hz
  refine tendsto_nhds_unique hz (tendsto_const_nhds.congr' (Eventually.of_forall fun m => ?_))
  let χ := cut m ∘ @energy N
  have hχ : ContDiff ℝ 1 χ := ((cut_smooth m).comp contDiff_energy).of_le (by simp)
  have he := hw (fun V => χ V • X V) (hχ.smul hc) (cut_compact m).smul_right
  dsimp only
  rw [← he,← integral_add (it m) (ib m)]
  refine integral_congr_ae (ae_of_all _ fun V => ?_)
  dsimp only
  rw [particleDivergence_smul (hχ.differentiable le_rfl V) (hc.differentiable le_rfl V)]
  unfold χ
  rw [particleGradient_comp_energy ((cut_smooth m).differentiable (by simp)),
    real_inner_smul_left,real_inner_smul_right,Function.comp_apply]
  ring

end FengWangKac.Sharp.Skew
