import FengWangKac.SharpCommonSpace
import FengWangKac.SharpFirstWeak
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# The smooth first marginal of a weak Kac trajectory

Uniform Lipschitz bounds upgrade weak time continuity to continuity at
each spatial point. Uniform Taylor remainders then give the result for
all derivatives, without selecting a jointly measurable particle density.
-/

noncomputable section
open MeasureTheory Set Metric
open scoped NNReal ContDiff
namespace FengWangKac.Sharp.Common
open HigherBernstein

theorem average_error {v : Velocity} (b : ContDiffBump v) {g : Velocity → ℝ}
    {K : ℝ≥0} (hl : LipschitzWith K g) :
    dist (g v) (∫ x, b.normed volume x * g x) ≤ K * b.rOut := by
  have h₁ : Integrable (fun x => b.normed volume x * g x) :=
    (b.continuous_normed.mul hl.continuous).integrable_of_hasCompactSupport
      b.hasCompactSupport_normed.mul_right
  have h₂ := (b.integrable_normed (μ := volume)).mul_const (g v)
  have h₃ := (b.integrable_normed (μ := volume)).mul_const (K*b.rOut : ℝ)
  have he : ∀ x, ‖b.normed volume x * g v - b.normed volume x * g x‖ ≤
      b.normed volume x * (K*b.rOut) := by
    intro x
    by_cases hx : b.normed volume x = 0
    · simp [hx]
    have hd : x ∈ ball v b.rOut := by
      rw [← b.support_normed_eq (μ := volume)]
      exact hx
    rw [← mul_sub,norm_mul,Real.norm_of_nonneg (b.nonneg_normed x),← dist_eq_norm]
    refine mul_le_mul_of_nonneg_left ((hl.dist_le_mul v x).trans ?_) (b.nonneg_normed x)
    rw [dist_comm]
    exact mul_le_mul_of_nonneg_left (mem_ball.mp hd).le (by positivity)
  have hh := (norm_integral_le_integral_norm _).trans (integral_mono (h₂.sub h₁).norm h₃ he)
  rwa [integral_sub' h₂ h₁,integral_mul_const,integral_mul_const,b.integral_normed,
    one_mul,one_mul,← dist_eq_norm] at hh

variable {n : ℕ} {hn : 1 ≤ n} {F : Configuration n → ℝ} {P : ℝ → Configuration n → ℝ}
  {g : Word → ℝ → Velocity → ℝ}

theorem Curve.agrees (h : Curve hn F g) (hP : IsWeakKacSolution P)
    (h₀ : P 0 =ᵐ[volume] F) (hf : ∀ V, 0 ≤ F V) (t : ℝ) (ht : 0 ≤ t) :
    g [] t =ᵐ[volume] oneVelocity hn (P t) := by
  have hp := h.init.decay []
  have hc := h.init.cont []
  have hh := h.first [] ht
  rw [joint_nil] at hp hc hh
  have hk := (response_solution hP h₀ hp hc hf t).first hn ht
  exact (hh.mono hk Filter.EventuallyLE.rfl).antisymm (hk.mono hh Filter.EventuallyLE.rfl)

theorem Curve.regular (h : Curve hn F g) (hP : IsWeakKacSolution P)
    (h₀ : P 0 =ᵐ[volume] F) (hf : ∀ V, 0 ≤ F V) : FirstRegular hn P (g []) := by
  have he := h.agrees hP h₀ hf
  have hc (v : Velocity) : ContinuousOn (fun t => g [] t v) (Ici 0) := by
    obtain ⟨K,hK⟩ := h.lip []
    apply continuousOn_of_uniform_approx_of_continuousOn
    intro u hu
    obtain ⟨ε,hε,hu⟩ := mem_uniformity_dist.mp hu
    let r := ε / (K+1:ℝ)
    have hr : 0 < r := by unfold r; positivity
    have hr' : K*r < ε := by
      have hx : r * (K+1:ℝ) = ε := div_mul_cancel₀ _ (by positivity)
      linarith
    let b : ContDiffBump v := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
    refine ⟨fun t => ∫ x, b.normed volume x * g [] t x,?_,
      fun t ht => hu ((average_error b (hK t ht)).trans_lt hr')⟩
    refine (continuous_oneVelocity hn hP (b.normed volume) b.contDiff_normed
      b.hasCompactSupport_normed).congr fun t ht => integral_congr_ae ?_
    filter_upwards [he t ht] with x hx
    rw [hx]
  refine ⟨he,fun _ ht => h.smooth ht [],fun I => ?_⟩
  apply (h.joint_cont hc I).congr
  intro z hz
  exact congrFun (h.ordered hz.1 I) z.2

theorem RegularInitial.firstRegular (h : RegularInitial F) (hn : 1 ≤ n)
    (hP : IsWeakKacSolution P) (h₀ : P 0 =ᵐ[volume] F) (hf : ∀ V, 0 ≤ F V) :
    ∃ g, FirstRegular hn P g ∧
      ∀ I t, 0 ≤ t → First hn t (joint I F) (partialD I (g t)) := by
  obtain ⟨g,hg⟩ := h.curve hn
  exact ⟨_,hg.regular hP h₀ hf,fun I t ht => by rw [hg.ordered ht I]; exact hg.first I ht⟩

end FengWangKac.Sharp.Common
