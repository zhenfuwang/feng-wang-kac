import FengWangKac.ShortFisherRoot
import FengWangKac.WeakTimeMassCutoff
import FengWangKac.LandauCoercivity

/-!
# Fisher coercivity of the square-root production

The score paired with the mean flux is a quadratic form plus a bounded
drift paired with the score. Completing a square absorbs the drift.
A Gaussian upper envelope supplies the required comparison between
the degenerate square-root weight and the full density.
-/

noncomputable section

open MeasureTheory Real Finset
open scoped InnerProductSpace

namespace FengWangKac.ShortFisher

variable {f : Velocity → ℝ} {G H K a A α : ℝ}

theorem meanFlux_pairing (hd : Differentiable ℝ f) (hp : ∀ v, 0 < f v)
    (hb : FluxBounds f G H) (hw : FluxWeight f K a) (v : Velocity) :
    ⟪logGradient f v,meanFlux f v⟫_ℝ =
      landauQuadratic f v (logGradient f v) + 2*coulombMoment f v (logGradient f v) := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let p := logGradient f v
  have he : (∑ i, ⟪p,e i⟫_ℝ * landauBilinear f v p (e i)) =
      landauQuadratic f v p := by
    have hi (i) := (hw.bilinear_integrable v p (e i)).const_mul ⟪p,e i⟫_ℝ
    simp only [landauBilinear, ← integral_const_mul]
    rw [← integral_finset_sum _ (fun i _ => hi i)]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [← mul_assoc, ← sum_mul, ← coulomb_basis e]
  have hc : LogCurvature f H := ⟨hb.hessian_nonneg,hb.diff,hb.hessian⟩
  rw [hc.meanFlux_component hw e,sum_sub_distrib,he]
  simp only [e,EuclideanSpace.basisFun_apply]
  rw [hw.coulomb_score_trace hd hp (mul_nonneg hb.gradient_nonneg hw.nonneg)
    (hw.gaussian_derivative hd hp hb.gradient_nonneg hb.gradient) v (logGradient f v)]
  ring

private theorem absorption {c r P x y z D : ℝ} (hc : 0 < c)
    (hr : 0 < r) (hP : 0 < P) (hy : 0 ≤ y) (hb : y*r ≤ P)
    (h : c*x^2/r - 2*x*D ≤ z) :
    c/(8*P) * (x^2 * y^2) - D^2/(2*c) * (r*y) ≤ y*z/4 := by
  have h₁ : c*x^2/(2*r) - 2*D^2*r/c ≤ z := by
    refine le_trans ?_ h
    field_simp
    nlinarith only [sq_nonneg (c*x - 2*D*r)]
  have h₂ : c/(8*P) * (x^2 * y^2) ≤ y/4 * (c*x^2/(2*r)) := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ x^2*y)]
  refine (sub_le_sub h₂ le_rfl).trans ?_
  calc
    _ = y/4 * (c*x^2/(2*r) - 2*D^2*r/c) := by ring
    _ ≤ y/4 * z := mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = _ := by ring

theorem root_bracket_bound (hA : 0 < A) (hα : 0 < α) :
    ∃ P > (0:ℝ), ∀ f : Velocity → ℝ, Continuous f →
      (∀ v, f v ≤ A * exp (-α * ‖v‖^2)) → ∀ v, root f v * bracket v^3 ≤ P := by
  let K := √A * exp (α/2/3) / (α/2/3)
  let a := 2 * (α/2/3)
  have hK : 0 < K := by unfold K; positivity
  have ha : 0 < a := by unfold a; positivity
  let g (w : Velocity) := K * exp (-a * ‖w‖^2)
  have hg : Continuous g := by unfold g; fun_prop
  have hw := MomentGrowth.weight_of_upper (g := g) hg (fun v => (mul_pos hK (exp_pos _)).le)
    hK ha (fun _ => le_rfl)
  refine ⟨K * exp (a/3)/(a/3),by positivity,fun f hf hu v => ?_⟩
  have h₁ := (root_weight hf hA hα hu).pointwise_bound hf.sqrt v
  rw [Real.norm_of_nonneg (show 0 ≤ root f v from Real.sqrt_nonneg _)] at h₁
  have h₂ := hw.pointwise_bound hg v
  rw [Real.norm_of_nonneg (show 0 ≤ g v from (mul_pos hK (exp_pos _)).le)] at h₂
  rw [pow_succ,← mul_assoc]
  have hv := bracket_pos v
  refine (mul_le_mul h₁ (le_self_pow₀ (bracket_ge_one v) (by decide : 2 ≠ (0:ℕ)))
    hv.le (mul_pos hK (exp_pos _)).le).trans (h₂.trans ?_)
  exact mul_le_of_le_one_right (by positivity)
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by exact neg_nonpos.mpr hw.pos.le)
      (sq_nonneg _)))

theorem production_lower (hA : 0 < A) (hα : 0 < α) :
    ∃ b > (0:ℝ), ∃ D : ℝ, ∀ f : Velocity → ℝ, PositiveDensity f →
      Differentiable ℝ f → (∀ v, f v ≤ A * exp (-α * ‖v‖^2)) →
      ∀ {G H}, FluxBounds f G H → ∀ v,
        b * (‖logGradient f v‖ ^ 2 * f v) - D * (bracket v^3 * root f v) ≤
          root f v * ⟪logGradient f v,meanFlux f v⟫_ℝ / 4 := by
  obtain ⟨P,hP,hb⟩ := root_bracket_bound hA hα
  obtain ⟨c,hc,hc'⟩ := landau_anisotropic_lower
    ((gaussian_integrable_velocity hα).const_mul A) (fun _ => (mul_pos hA (exp_pos _)).le)
  let K := A * exp (α / 3) / (α / 3)
  let a := 2 * (α / 3)
  let B := 4 * K * fluxEnvelopeMass a
  refine ⟨c/(8*P),by positivity,B^2/(2*c),?_⟩
  intro f hp hd hu G H hf v
  let p := logGradient f v
  have hw : FluxWeight f K a := MomentGrowth.weight_of_upper hd.continuous
    (fun w => (hp.pos w).le) hA hα hu
  have h₁ := hc' f (fun w => (hp.pos w).le) hp.mass (ae_of_all _ hu) v p
    (hw.landau_integrable v p)
  have h₂ : - (‖p‖ * B) ≤ coulombMoment f v p :=
    neg_le.mp ((neg_le_abs _).trans (hw.coulombMoment_bound v p))
  have h₃ : c * ‖p‖ ^ 2 / bracket v ^ 3 ≤ landauQuadratic f v p :=
    le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (sq_nonneg _)) hc.le) (pow_pos (bracket_pos v) _).le) h₁
  have he : root f v ^ 2 = f v := Real.sq_sqrt (hp.pos v).le
  rw [meanFlux_pairing hd hp.pos hf hw]
  have hx : c * ‖p‖ ^ 2 / bracket v ^ 3 - 2*‖p‖*B ≤
      landauQuadratic f v p + 2*coulombMoment f v p := by linarith only [h₂,h₃]
  have hh := absorption hc (pow_pos (bracket_pos v) 3) hP (root_pos hp.pos v).le
    (hb f hd.continuous hu v) hx
  rw [he] at hh
  exact hh

end FengWangKac.ShortFisher
