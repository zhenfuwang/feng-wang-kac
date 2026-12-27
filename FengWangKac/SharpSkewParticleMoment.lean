import FengWangKac.SharpFirstMajor
import FengWangKac.SharpSkewReference
import FengWangKac.SharpDualInput

/-! # Absolute score and translated velocity moments in the skew test -/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Skew
open DualFlux

variable {N : ℕ} {f g ψ : Velocity → ℝ} {φ : Velocity → Velocity}
  {P R : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {G H l L : ℝ} {μ : Measure Velocity}

theorem shifted_fourth {w : Configuration N → Velocity} (hm : Measurable w)
    (hi : Integrable P) (hp : 0 ≤ᵐ[volume] P)
    (hw : Integrable (fun V => bracket (w V)^4 * P V)) (u : Velocity) :
    Integrable (fun V => bracket (w V - u)^4 * P V) := by
  have hb : Continuous bracket := by unfold bracket; fun_prop
  have ht := ((hb.measurable.comp (hm.sub (measurable_const (a := u)))).pow_const 4)
  refine ((hw.add'' (hi.const_mul (‖u‖^4))).const_mul 8).mono'
    (ht.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
  filter_upwards [hp] with V hv
  change 0 ≤ P V at hv
  have hg : bracket (w V-u) ≤ bracket (w V) + ‖u‖ := by
    simpa [add_comm] using bracket_le_dist_add (w V-u) (w V)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ bracket (w V-u)^4 * P V),
    ← add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (bracket_pos _).le hg 4).trans
    (First.add_fourth _ _)) hv

theorem absolute_score_sq (h : FluxBounds f G H) (i : Fin N)
    (hi : Integrable P) (hp : 0 ≤ᵐ[volume] P) (hm : AEMeasurable (shiftScore f A) volume)
    (ha : Integrable (fun V => ‖shiftScore f A V i‖^2 * P V))
    (hb : Integrable (fun V => bracket (V i)^2 * P V)) :
    AEMeasurable (fun V => A V i) volume ∧ Integrable (fun V => ‖A V i‖^2 * P V) := by
  have he (V) : A V i = shiftScore f A V i + logGradient f (V i) := by
    simp only [shiftScore,Pi.sub_apply,productScore,sub_add_cancel]
  have hx : AEMeasurable (fun V => A V i) volume := by
    simp_rw [he]
    exact ((measurable_pi_apply i).comp_aemeasurable hm).add
      (h.diff.continuous.measurable.comp (measurable_pi_apply i)).aemeasurable
  refine ⟨hx,((ha.add'' (hb.const_mul (G^2))).const_mul 2).mono'
    ((hx.norm.pow_const 2).aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_⟩
  filter_upwards [hp] with V hv
  change 0 ≤ P V at hv
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖A V i‖^2 * P V),← mul_assoc (G^2),
    ← add_mul,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hv
  have hu := (norm_add_le (shiftScore f A V i) (logGradient f (V i))).trans
    (add_le_add le_rfl (h.gradient (V i)))
  rw [he]
  refine (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans ?_
  nlinarith only [sq_nonneg (‖shiftScore f A V i‖ - G * bracket (V i))]

theorem bracket_small_power {b : ℕ} (hb : b ≤ 8) (hg : Integrable g) (hp : ∀ v, 0 ≤ g v)
    (ht : Integrable (fun v => bracket v^8 * g v)) :
    Integrable (fun v => bracket v^b * g v) := by
  have hx : Continuous bracket := by unfold bracket; fun_prop
  refine ht.mono' ((hx.pow b).aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards with v
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (bracket_pos _).le _) (hp v))]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (bracket_ge_one v) hb) (hp v)

end FengWangKac.Sharp.Skew
