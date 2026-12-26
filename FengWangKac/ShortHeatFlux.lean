import FengWangKac.ShortHeatFisher
import FengWangKac.ShortHeatMoment

/-!
# The entropy flux on velocity space

The product rule splits the flux divergence into the time derivative of
the weighted entropy, the positive Fisher term, and one term from the
spatial weight. The latter is absorbed up to a uniform Gaussian moment.
-/

noncomputable section
open MeasureTheory Real Set InnerProductSpace
open scoped InnerProductSpace

namespace FengWangKac.ShortHeat

variable {s a T α : ℝ} {g : Velocity → ℝ}

def multiplier (g : Velocity → ℝ) (s : ℝ) (x : Velocity) :=
  weight x * (log (flow g s x) + 1)
def transport (g : Velocity → ℝ) (s : ℝ) (x : Velocity) :=
  multiplier g s x • gradient (flow g s) x
def entropyRate (g : Velocity → ℝ) (s : ℝ) (x : Velocity) :=
  multiplier g s x * velocityDivergence (gradient (flow g s)) x

theorem weightedFisher_eq (g : Velocity → ℝ) (s : ℝ) (x : Velocity) :
    weightedFisher g s x = weight x * fisher g s x := by
  unfold weightedFisher weight
  rw [← bracket_sq, ← pow_mul]

theorem Admissible.multiplier_diff (h : Admissible α g) (hs : 0 < s) :
    Differentiable ℝ (multiplier g s) :=
  weight_diff.mul (((flow_space h.integrable hs).log
    (fun x => (h.flow_pos hs x).ne')).add_const (1:ℝ))

theorem Admissible.transport_diff (h : Admissible α g) (hs : 0 < s) :
    Differentiable ℝ (transport g s) :=
  (h.multiplier_diff hs).smul (gradient_space h.integrable hs)

theorem Admissible.gradient_multiplier (h : Admissible α g) (hs : 0 < s) (x : Velocity) :
    gradient (multiplier g s) x =
      weight x • ((flow g s x)⁻¹ • gradient (flow g s) x) +
        (log (flow g s x) + 1) • gradient weight x := by
  have hd := flow_space h.integrable hs x
  have hp := (h.flow_pos hs x).ne'
  unfold multiplier
  rw [velocity_gradient_mul (weight_diff x) ((hd.log hp).add_const (1:ℝ))]
  simp only [gradient, fderiv_add_const, fderiv.log hd hp, map_smulₛₗ,
    starRingEnd_apply, star_trivial]

theorem Admissible.transport_identity (h : Admissible α g) (hs : 0 < s) (x : Velocity) :
    velocityDivergence (transport g s) x =
      entropyRate g s x + weightedFisher g s x +
        (log (flow g s x) + 1) * ⟪gradient weight x,gradient (flow g s) x⟫_ℝ := by
  unfold transport
  rw [velocityDivergence_smul (h.multiplier_diff hs x) (gradient_space h.integrable hs x),
    h.gradient_multiplier hs,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_left,real_inner_self_eq_norm_sq, weightedFisher_eq]
  unfold entropyRate fisher
  ring

private theorem square_absorb {u : ℝ} (hu : 0 < u) (b : ℝ) :
    2 * (4 * |log u + 1| * b) ≤ b^2/u + 16 * ((log u + 1)^2 * u) := by
  apply (mul_le_mul_iff_left₀ hu).mp
  rw [add_mul, div_mul_cancel₀ _ hu.ne']
  have hs := sq_nonneg (b - 4 * |log u + 1| * u)
  rw [sub_sq,mul_pow,mul_pow,sq_abs] at hs
  linarith only [hs]

theorem Admissible.fisher_le (h : Admissible α g) (hα : 0 < α)
    (hs : 0 < s) (hst : s ≤ T) (x : Velocity) :
    weightedFisher g s x ≤ 2 * velocityDivergence (transport g s) x -
      2 * entropyRate g s x + 400 * moment α T x := by
  let u := flow g s x
  let q := gradient (flow g s) x
  have hu : 0 < u := h.flow_pos hs x
  have h₁ := (log_root hu (h.flow_le_one hα hs x)).2.trans
    (mul_le_mul_of_nonneg_left (h.root_bound hα hs hst x) (by norm_num))
  have h₂ : -((log u + 1) * ⟪gradient weight x,q⟫_ℝ) ≤
      weight x * (4 * |log u + 1| * ‖q‖) := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (weight_gradient x) (norm_nonneg _))) (abs_nonneg _)).trans_eq ?_
    ring
  rw [h.transport_identity hs,weightedFisher_eq]
  change weight x * (‖q‖^2/u) ≤
    2 * (entropyRate g s x + weight x * (‖q‖^2/u) + (log u + 1) * ⟪gradient weight x,q⟫_ℝ) -
      2 * entropyRate g s x + 400 * (weight x * rootEnvelope α T x)
  linarith only [h₂, mul_le_mul_of_nonneg_left h₁ (weight_pos x).le,
    mul_le_mul_of_nonneg_left (square_absorb hu ‖q‖) (weight_pos x).le]

end FengWangKac.ShortHeat
