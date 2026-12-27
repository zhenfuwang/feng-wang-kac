import FengWangKac.SharpCrossFisher
import FengWangKac.SharpBalanceColumn

/-! # A uniform Fisher bound for the Gaussian reference profile -/

noncomputable section
open MeasureTheory Real
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Cross
open DualFlux

variable {N r : ℕ} {l L G H p M B D I c Q d : ℝ} {f g s : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {φ : Velocity → Velocity}

def profileCost (l L G : ℝ) := G^2 * bracketCost l L 2

theorem profile_information (hl : 0 < l) (hL : 0 < L) (hf : GaussianProfile l L f)
    (hb : FluxBounds f G H) :
    Integrable (fun v => ‖logGradient f v‖^2 * f v) ∧
    (∫ v, ‖logGradient f v‖^2 * f v) ≤ profileCost l L G := by
  obtain ⟨hi,ha⟩ := bracket_power hl hL hf (by decide : 0 < 2)
  rw [Balance.integrable_law_iff] at hi
  rw [PositiveDensity.integral_law] at ha
  have hj := Balance.score_weight hb hf.integrable (fun v => (hf.pos v).le) hi
  refine ⟨hj,(integral_mono hj (hi.const_mul (G^2)) fun v => ?_).trans ?_⟩
  · rw [← mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb.gradient v) _)
      (hf.pos v).le
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left ha (sq_nonneg _)

theorem profile_fisher (hl : 0 < l) (hL : 0 < L) (hf : GaussianProfile l L f)
    (hc : ContDiff ℝ 1 f) (hb : FluxBounds f G H) :
    Fisher f (√(profileCost l L G)) := by
  intro X hx hk
  obtain ⟨hi,ha⟩ := profile_information hl hL hf hb
  have hj := sq_int hf.integrable hx hk
  have hm := (hb.diff.continuous.inner hx.continuous).aemeasurable.mul
    hf.integrable.aemeasurable
  have he (v) : 0 ≤ ‖logGradient f v‖^2 * f v ∧ 0 ≤ ‖X v‖^2 * f v ∧
      (⟪logGradient f v,X v⟫_ℝ * f v)^2 ≤ ‖logGradient f v‖^2 * f v * (‖X v‖^2 * f v) := by
    have hp := hf.pos v
    refine ⟨by positivity,by positivity,?_⟩
    rw [mul_pow,← sq_abs]
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2) (sq_nonneg _)).trans_eq
        (by ring)
  have hu := (Balance.cauchy hi hm hj he ha le_rfl).2
  rw [compact_ibp hc hx hk,abs_neg]
  simp_rw [gradient_eq_density_smul_logGradient (hc.differentiable le_rfl) hf.pos,
    real_inner_smul_left,mul_comm (f _)]
  exact hu

theorem hardy_sum (hl : 0 < l) (hL : 0 < L) (hf : GaussianProfile l L f)
    (hb : FluxBounds f G H) (hc : ContDiff ℝ ∞ f) (hd : ContDiff ℝ ∞ g)
    (hi : Integrable g) (hg : ∀ v, 0 ≤ g v) (hI : 0 ≤ I) (hw : Fisher g I) :
    Hardy (g+f) ((I+√(profileCost l L G))^2) := by
  have hh := profile_fisher hl hL hf (hc.of_le (by simp)) hb
  have hv : Fisher (g+f) (I+√(profileCost l L G)) :=
    hw.add hh hI (sqrt_nonneg _) hi hf.integrable hg (fun v => (hf.pos v).le)
  exact hv.hardy (by positivity) (hd.add hc) (fun v => add_pos_of_nonneg_of_pos (hg v)
    (hf.pos v)) (hi.add hf.integrable)

end FengWangKac.Sharp.Cross
