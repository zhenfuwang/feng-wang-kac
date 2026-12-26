import FengWangKac.DefectLimitPoint
import FengWangKac.FluxRewriteIntegrability
import FengWangKac.ScoreReference

/-! # Convergence of the pair integrals on an energy sublevel -/

noncomputable section
open MeasureTheory Real Filter Finset
open scoped Topology InnerProductSpace

namespace FengWangKac.DefectLimit

variable {f : Velocity → ℝ} {g : ℕ → Velocity → ℝ} {G H G' H' K : ℝ}
  {N : ℕ} {F : Configuration N → ℝ} {A : Configuration N → Configuration N} {i j : Fin N}

theorem bracket_bound {V : Configuration N} (hV : V ∈ lowEnergy K N) (i : Fin N) :
    bracket (V i) ^ 2 ≤ K * N :=
  (single_le_sum (f := fun k => bracket (V k) ^ 2) (fun _ _ => sq_nonneg _)
    (mem_univ i)).trans hV

theorem directed_bound (h : FluxBounds f G H) {v w : Velocity} (hne : v ≠ w)
    {M : ℝ} (hv : bracket v ^ 2 ≤ M) (hw : bracket w ^ 2 ≤ M) :
    ‖directedDefect f v w‖ ≤
      3 * (30 * H * (M + M)) * ‖v-w‖⁻¹ + (3 * G + 5 * H) * M * (G * M) := by
  have hp := bracket_pos v
  have hG := h.gradient_nonneg
  have hH := h.hessian_nonneg
  have hM := (sq_nonneg _).trans hv
  have hd := (velocityDivergence_le (h.differentiableAt_flux hne)).trans
    (mul_le_mul_of_nonneg_left (h.flux_derivative_le hne) (by norm_num))
  have hi := (abs_real_inner_le_norm (collisionFlux f v w) (logGradient f v)).trans
    (mul_le_mul (h.flux_right v w) (h.gradient v) (norm_nonneg _) (by positivity))
  rw [directedDefect,Real.norm_eq_abs]
  refine (abs_add_le _ _).trans (add_le_add (hd.trans ?_) (hi.trans ?_))
  · rw [div_eq_mul_inv,← mul_assoc]
    gcongr
  have hv' : bracket v ≤ M :=
    (le_self_pow₀ (bracket_ge_one v) (by decide : 2 ≠ (0:ℕ))).trans hv
  gcongr

theorem pair_integral (ha : HasWeakScore F A) (hi : Integrable F) (hn : 0 ≤ᵐ[volume] F)
    (hs : Function.support F ⊆ lowEnergy K N) (hf : FluxBounds f G H)
    (hg : ∀ n, FluxBounds (g n) G' H')
    (h₁ : ∀ x, Tendsto (fun n => logGradient (g n) x) atTop (𝓝 (logGradient f x)))
    (h₂ : ∀ x, Tendsto (fun n => logHessian (g n) x) atTop (𝓝 (logHessian f x)))
    (he : i ≠ j) :
    Tendsto (fun n => ∫ V, directedDefect (g n) (V i) (V j) * F V) atTop
      (𝓝 (∫ V, directedDefect f (V i) (V j) * F V)) := by
  have hp := ha.relative hi hs hf.diff.continuous
  have hsep := hp.inverse_separation hi hn hs hf.diff.continuous he
  let M := K*N
  have hdom := (hsep.norm.const_mul (3 * (30 * H' * (M+M)))).add
    (hi.norm.const_mul ((3 * G' + 5 * H') * M * (G' * M)))
  refine tendsto_integral_of_dominated_convergence _ (fun n =>
    ((ha.relative hi hs (hg n).diff.continuous).integrable_directed hi hn hs (hg n) he).1)
    hdom ?_ ?_
  · intro n
    filter_upwards [ae_velocities_ne he] with V hv
    by_cases hz : F V = 0
    · simp [hz]
    have hV := hs hz
    simp only [Pi.add_apply,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖V i - V j‖⁻¹)]
    exact (mul_le_mul_of_nonneg_right
      (directed_bound (hg n) hv (bracket_bound hV i) (bracket_bound hV j)) (norm_nonneg _)).trans_eq
      (by unfold M; ring)
  filter_upwards [ae_velocities_ne he] with V hv
  exact (directed hf hg h₁ h₂ hv).mul_const _

end FengWangKac.DefectLimit
