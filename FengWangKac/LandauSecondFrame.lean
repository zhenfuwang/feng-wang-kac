import FengWangKac.LandauSecond
import FengWangKac.LandauDerivativeSpectral
import FengWangKac.BernsteinMixed

/-!
# Second derivative of a frozen Hessian contraction

In an orthonormal eigenbasis, a symmetric contraction is a sum of three
quadratic forms with fixed weights. This transfers Lemma 2.7 to the
second-order coefficient term in Lemma 2.8.
-/

noncomputable section

open MeasureTheory Real
open scoped InnerProductSpace

namespace FengWangKac
open Bernstein

variable {σ : Velocity → DiffusionFrame} {C : ℝ}

private theorem spectral_directional {F : Fin 3 → Velocity → ℝ}
    (hd : ∀ i, Differentiable ℝ (F i)) (μ : Fin 3 → ℝ) (q : Velocity) :
    D q (fun x => ∑ i, μ i * F i x) = fun x => ∑ i, μ i * D q (F i) x := by
  funext x
  have he : HasFDerivAt (fun y => ∑ i, μ i * F i y) (∑ i, μ i • fderiv ℝ (F i) x) x :=
    HasFDerivAt.fun_sum fun i _ => (hd i x).hasFDerivAt.const_mul (μ i)
  simp only [D, he.fderiv, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]

/-- A basis-free transfer from directional matrix estimates to contractions
with an arbitrary fixed symmetric operator. -/
theorem frameHessian_second_bound
    (hd : ∀ p, Differentiable ℝ (fun x => frameQuadratic (σ x) p))
    (hd' : ∀ p q, Differentiable ℝ (D q (fun x => frameQuadratic (σ x) p)))
    (hb : ∀ v p q r, |D r (D q (fun x => frameQuadratic (σ x) p)) v| ≤
      C / bracket v ^ 3 * ‖p‖ ^ 2 * ‖q‖ * ‖r‖)
    (H : Velocity →L[ℝ] Velocity) (hH : ∀ x y, ⟪H x, y⟫_ℝ = ⟪H y, x⟫_ℝ) (q : Velocity) :
    Differentiable ℝ (D q (fun x => frameHessian (σ x) H)) ∧
      ∀ v r, |D r (D q (fun x => frameHessian (σ x) H)) v| ≤
        3 * C / bracket v ^ 3 * ‖H‖ * ‖q‖ * ‖r‖ := by
  obtain ⟨e, μ, hs⟩ := frameHessian_spectral hH
  let F (i : Fin 3) (x : Velocity) := frameQuadratic (σ x) (e i)
  have he : (fun x => frameHessian (σ x) H) = fun x => ∑ i, μ i * F i x :=
    funext fun x => (hs (σ x)).1
  have hF : ∀ i, Differentiable ℝ (F i) := fun i => hd (e i)
  have hD : ∀ i, Differentiable ℝ (D q (F i)) := fun i => hd' (e i) q
  have hμ (i : Fin 3) : |μ i| ≤ ‖H‖ := by
    have ht := (hs (fun _ => e i)).1
    have hi (j : Fin 3) : ⟪e j, e i⟫_ℝ = if j = i then 1 else 0 :=
      by
        by_cases hij : j = i
        · rw [hij, if_pos rfl, real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow]
        · rw [if_neg hij, e.orthonormal.2 hij]
    simp only [frameHessian, frameQuadratic, hi, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at ht
    have hμi : ⟪H (e i), e i⟫_ℝ = μ i := by
      norm_num [ite_pow] at ht
      linarith only [ht]
    rw [← hμi]
    exact (abs_real_inner_le_norm _ _).trans (by
      rw [e.orthonormal.1 i, mul_one]; simpa only [e.orthonormal.1 i, mul_one] using (H.le_opNorm (e i)))
  rw [he, spectral_directional hF]
  refine ⟨Differentiable.fun_sum (fun i _ => (hD i).const_mul _), ?_⟩
  intro v r
  rw [spectral_directional hD]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin 3, ‖H‖ * (C / bracket v ^ 3 * ‖q‖ * ‖r‖) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      refine mul_le_mul (hμ i) ?_ (abs_nonneg _) (norm_nonneg _)
      simpa only [F, e.orthonormal.1 i, one_pow, mul_one] using hb v (e i) q r
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
      ring

/-- Gaussian version of the frozen contraction estimate. The diffusion
frame is allowed to vary arbitrarily subject to the quadratic form identity. -/
theorem landau_second_frame {A α G : ℝ} (hA : 0 < A) (hα : 0 < α) (hG : 0 ≤ G) :
    ∃ M > (0 : ℝ), ∀ f : Velocity → ℝ, Differentiable ℝ f → (∀ v, 0 < f v) →
      (∀ᵐ v ∂volume, f v ≤ A * exp (-α * ‖v‖ ^ 2)) →
      (∀ w, ‖logGradient f w‖ ≤ G * bracket w) →
      ∀ σ : Velocity → DiffusionFrame, (∀ x p, frameQuadratic (σ x) p = landauQuadratic f x p) →
      ∀ H : Velocity →L[ℝ] Velocity, (∀ x y, ⟪H x, y⟫_ℝ = ⟪H y, x⟫_ℝ) → ∀ q,
        Differentiable ℝ (D q (fun x => frameHessian (σ x) H)) ∧
        ∀ v r, |D r (D q (fun x => frameHessian (σ x) H)) v| ≤
          M / bracket v ^ 3 * ‖H‖ * ‖q‖ * ‖r‖ := by
  obtain ⟨C,hC,hs⟩ := landau_second_derivative hA hα hG
  obtain ⟨_,_,hd⟩ := landau_derivative_upper A α hA hα
  refine ⟨3 * C, by positivity, ?_⟩
  intro f hf hp hu hg σ hσ H hH q
  refine frameHessian_second_bound (C := C) ?_ ?_ ?_ H hH q
  · simp_rw [hσ]
    exact fun p x => (hd f hf.continuous.aestronglyMeasurable (fun v => (hp v).le) hu x p).1
  · simp_rw [hσ]
    exact fun p q x => (hs f hf hp hu hg x p q).1
  · simp_rw [hσ]
    exact fun v p q => (hs f hf hp hu hg v p q).2

end FengWangKac
