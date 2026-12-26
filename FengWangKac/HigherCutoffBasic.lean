import FengWangKac.BernsteinCutoff
import FengWangKac.Flux

/-!
# Weights in the higher-order Bernstein argument

The degree j can be arbitrary. The constant cutoff gives the untruncated
weight. The same normalization works for the squared compact cutoff.
-/

noncomputable section
open Real Set
open scoped ContDiff InnerProductSpace

namespace FengWangKac.Higher

def weightedCutoff (j : ℕ) (χ : Velocity → ℝ) (v : Velocity) :=
  χ v / bracket v ^ (2 * j)

/-- Bounds for the drift-diffusion operator and the quadratic error
in the weighted product rule. -/
def WeightEstimate (j : ℕ) (C G D : ℝ) (φ : Velocity → ℝ) : Prop :=
  ∀ (v : Velocity) (σ : DiffusionFrame) (p : Velocity), 0 < φ v →
    (∀ w, frameQuadratic σ w ≤ C / bracket v * ‖w‖ ^ 2) → ‖p‖ ≤ G * bracket v →
    |frameLaplacian σ φ v + 2 * frameBilinear σ p (gradient φ v)| ≤
      D / bracket v ^ (2 * j + 1) ∧
    frameQuadratic σ (gradient φ v) / φ v ≤ D / bracket v ^ (2 * j + 3)

theorem weightedCutoff_smooth (j : ℕ) {χ : Velocity → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (weightedCutoff j χ) := by
  have hb : ContDiff ℝ ∞ bracket :=
    (contDiff_const.add (ContDiff.norm_sq (𝕜 := ℝ) contDiff_id)).sqrt
      (fun v => by dsimp; positivity)
  exact hχ.div (hb.pow _) (fun v => pow_ne_zero _ (bracket_pos v).ne')

theorem weightedCutoff_pos (j : ℕ) {χ : Velocity → ℝ} {v : Velocity} (h : 0 < χ v) :
    0 < weightedCutoff j χ v := div_pos h (pow_pos (bracket_pos v) _)

theorem weightedCutoff_cancel (j : ℕ) (χ : Velocity → ℝ) (v : Velocity) :
    bracket v ^ (2 * j) * weightedCutoff j χ v = χ v := by
  rw [weightedCutoff,mul_div_cancel₀ _ (pow_ne_zero _ (bracket_pos v).ne')]

namespace Cutoff

/-- Rescale both directional derivatives to order zero. -/
def first (j : ℕ) (χ : Velocity → ℝ) (v w : Velocity) :=
  bracket v ^ (2 * j) * bracket v * ⟪gradient (weightedCutoff j χ) v,w⟫_ℝ

def second (j : ℕ) (χ : Velocity → ℝ) (v w : Velocity) :=
  bracket v ^ (2 * j) * bracket v ^ 2 * directionalSecond (weightedCutoff j χ) v w

/-- The factor χ in the squared derivative bound is needed at the edge
of the support. -/
structure Bounds (j : ℕ) (M : ℝ) (χ : Velocity → ℝ) : Prop where
  range : ∀ v, χ v ∈ Icc (0 : ℝ) 1
  square : ∀ v, 0 < χ v → ∀ w, first j χ v w ^ 2 ≤ M * χ v * ‖w‖ ^ 2
  hessian : ∀ v, 0 < χ v → ∀ w, |second j χ v w| ≤ M * ‖w‖ ^ 2

variable {j : ℕ} {M : ℝ} {χ : Velocity → ℝ}

theorem first_bound {a d s : ℝ} (hm : 1 ≤ M) (ha : a ≤ 1) (hs : 0 ≤ s)
    (hd : d ^ 2 ≤ M * a * s ^ 2) : |d| ≤ M * s := by
  have hM : 0 < M := zero_lt_one.trans_le hm
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs,mul_pow]
  exact hd.trans (mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right hM.le ha).trans (le_self_pow₀ hm (by decide))) (sq_nonneg _))

theorem Bounds.gradient (h : Bounds j M χ) (hm : 1 ≤ M) (v : Velocity) (hv : 0 < χ v)
    (w : Velocity) : |first j χ v w| ≤ M * ‖w‖ :=
  first_bound hm (h.range v).2 (norm_nonneg _) (h.square v hv w)

end Cutoff
end FengWangKac.Higher
