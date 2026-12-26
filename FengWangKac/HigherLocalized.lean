import FengWangKac.HigherWeighted
import FengWangKac.HigherScore
import FengWangKac.HigherCutoffBasic

/-!
# The localized order-two inequality

The error uses the uncut normalized Hessian square. This keeps the
constant uniform as the cutoff approaches zero. The preceding order
provides precisely the negative term needed to absorb this error.
-/

noncomputable section
open Real Set
open scoped ContDiff

namespace FengWangKac
namespace Higher

/-- Scalar bookkeeping for the time-independent weights in Section 2.3. -/
theorem normalize_weight {n : ℕ} {w E B C D μ ν X R : ℝ}
    (hr : 1 ≤ R) (hw : 0 < w) (hw' : w ≤ 1 / R ^ n)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hx : 0 ≤ X)
    (hb : B ≤ C * (X / R + R ^ n / R))
    (hμ : μ ≤ D / R ^ (n+1)) (hν : ν ≤ D / R ^ (n+3)) :
    w * (-E / 2 + B) + (μ + 8 * ν) * X ≤
      -(w * E / 2) + (C + 9 * D) * (X / R ^ n + 1) / R := by
  have hr' := zero_lt_one.trans_le hr
  have hν' : ν ≤ D / R ^ (n+1) := hν.trans
    (div_le_div_of_nonneg_left hd (by positivity) (pow_le_pow_right₀ hr (by omega)))
  have h₁ : w * B ≤ 1 / R ^ n * (C * (X / R + R ^ n / R)) :=
    (mul_le_mul_of_nonneg_left hb hw.le).trans (mul_le_mul_of_nonneg_right hw' (by positivity))
  have h₂ : (μ + 8 * ν) * X ≤ (D / R ^ (n+1) + 8 * (D / R ^ (n+1))) * X :=
    mul_le_mul_of_nonneg_right (add_le_add hμ (mul_le_mul_of_nonneg_left hν' (by norm_num))) hx
  calc
    _ = -(w * E / 2) + (w * B + (μ + 8 * ν) * X) := by ring
    _ ≤ _ := by
      apply add_le_add le_rfl
      apply (add_le_add h₁ h₂).trans
      rw [pow_succ]
      field_simp
      linarith only [mul_nonneg hd (pow_nonneg hr'.le n)]

/-- A common localization estimate for all finite families of quotients. -/
theorem localized_squares {ι : Type*} [Fintype ι]
    {S : DiffusionFrame} {p : Velocity} {χ : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
    {t : ℝ} {v : Velocity} {E C D A G : ℝ} {j : ℕ}
    (hχ : ContDiff ℝ ∞ χ) (hw : 0 < χ v) (hw' : χ v ≤ 1)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hwt : WeightEstimate j A G D (weightedCutoff j χ))
    (hS : ∀ w, frameQuadratic S w ≤ A / bracket v * ‖w‖ ^ 2) (hp : ‖p‖ ≤ G * bracket v)
    (hs : ContDiff ℝ ∞ (u t)) (ht : DifferentiableAt ℝ (fun s => u s v) t)
    (g : ι → Velocity → ℝ) (hg : ∀ i, DifferentiableAt ℝ (g i) v)
    (hu : u t = fun x => ∑ i, g i x ^ 2)
    (he : E = ∑ i, frameQuadratic S (gradient (g i) v))
    (hb : scoreOperator S p u t v ≤ -E +
      C * (u t v / bracket v + bracket v ^ (2 * j) / bracket v)) :
    scoreOperator S p (fun s x => weightedCutoff j χ x * u s x) t v ≤
      -(weightedCutoff j χ v * E / 2) +
      (C + 9 * D) * (u t v / bracket v ^ (2 * j) + 1) / bracket v := by
  have hpos := weightedCutoff_pos j hw
  obtain ⟨hμ,hν⟩ := hwt v S p hpos hS hp
  have h2 : (1 + 1 : WithTop ℕ∞) ≤ ∞ :=
    WithTop.coe_le_coe.mpr (show (1 + 1 : ℕ∞) ≤ ⊤ from le_top)
  have h := scoreOperator_weighted ((weightedCutoff_smooth j hχ).of_le h2) hpos
    (hs.of_le h2) ht g hg hu he hb
  have hv := bracket_pos v
  have hx : 0 ≤ u t v := by rw [hu]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact h.trans (normalize_weight (bracket_ge_one v) hpos
    (div_le_div_of_nonneg_right hw' (by positivity)) hc hd hx le_rfl hμ hν)

end Higher
open Higher Bernstein

/-- The localized inequality at order two, uniform over the weight family. -/
theorem localized_hessian_of_gaussian {l L G : ℝ} (hl : 0 < l) (hL : 0 < L) (hG : 0 ≤ G) :
    ∃ C > (0 : ℝ), ∀ u σ, IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      ∀ t, 0 < t → GaussianProfile l L (u t) →
      (∀ w, ‖logGradient (u t) w‖ ≤ G * bracket w) → ∀ v,
      ∀ (χ : Velocity → ℝ) (A D : ℝ), ContDiff ℝ ∞ χ → 0 < χ v → χ v ≤ 1 → 0 ≤ D →
      WeightEstimate 2 A G D (weightedCutoff 2 χ) →
      (∀ w, frameQuadratic (σ t v) w ≤ A / bracket v * ‖w‖ ^ 2) →
      scoreOperator (σ t v) (logGradient (u t) v)
        (fun s x => weightedCutoff 2 χ x * hessianRatio (u s) x) t v ≤
        -(weightedCutoff 2 χ v * hessianEnergy (σ t v) (u t) v / 2) +
        (C + 9 * D) * (hessianRatio (u t) v / bracket v ^ 4 + 1) / bracket v := by
  obtain ⟨C,hC,hb⟩ := hessian_inequality_of_gaussian hl hL hG
  refine ⟨C,hC,?_⟩
  intro u σ h hu t ht hg hs v χ A D hχ hw hw' hD hwt hS
  have hf : ContDiff ℝ ∞ (u t) := smooth_space hu ht
  have h₁ := ratio_inequality h hu ht hg.pos (hb u σ h hu t ht hg hs v)
  have h₂ : DifferentiableAt ℝ (fun s => hessianRatio (u s) v) t :=
    (square_time hu ht v).div ((h.time t ht v).pow 2) (pow_ne_zero _ (hg.pos v).ne')
  refine localized_squares (u := fun s => hessianRatio (u s)) hχ hw hw' hC.le hD hwt hS (hs v)
    (ratio_smooth hf hg.pos) h₂ (hessianEntry (u t))
    (fun k => (entry_smooth hf hg.pos k).differentiable (by simp) v) (ratio_eq _) rfl ?_
  have hv := bracket_pos v
  rwa [show bracket v ^ (2 * 2) / bracket v = bracket v ^ 3 by
    norm_num; field_simp]

end FengWangKac
