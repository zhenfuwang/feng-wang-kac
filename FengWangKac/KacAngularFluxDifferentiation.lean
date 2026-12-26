import FengWangKac.KacAngularFluxBasic

/-!
# Second angular derivative of a radial convolution

The observation derivative acts on both the kernel and the rotating
direction. After accounting for the resulting first-order term,
simultaneous rotation moves the two angular derivatives to the source.
-/

noncomputable section
open MeasureTheory
open scoped ContDiff

namespace FengWangKac

open KacAngular Bernstein

variable {N : ℕ} {ρ g : Configuration N → ℝ}

namespace KacAngular

theorem square (hρ : ContDiff ℝ ∞ ρ) (i j : Fin N) (k : Fin 3) (V : Configuration N) :
    angular (angular ρ i j k) i j k V =
      D (direction i j k V) (D (direction i j k V) ρ) V +
      D (direction i j k (direction i j k V)) ρ V := by
  let X := direction i j k
  have hd := hρ.differentiable (by simp)
  have hd' := (hρ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) V
  have he : angular ρ i j k = fun U => fderiv ℝ ρ U (X U) :=
    funext fun U => angular_eq_fderiv (hd U) i j k
  rw [angular_eq_fderiv ((contDiff_angular hρ i j k).differentiable (by simp) V),he]
  unfold D
  rw [(hd'.hasFDerivAt.clm_apply X.hasFDerivAt).fderiv,
    (hd'.hasFDerivAt.clm_apply (hasFDerivAt_const (X V) V)).fderiv]
  simp [X,add_comm]

theorem shift (hρ : ContDiff ℝ ∞ ρ) (p W : Configuration N) :
    D p (fun U => ρ (U-W)) = fun U => D p ρ (U-W) := by
  funext U
  have hd := (hρ.differentiable (by simp) (U-W)).hasFDerivAt.comp U
    ((hasFDerivAt_id U).sub_const W)
  change fderiv ℝ (ρ ∘ (fun Y => id Y - W)) U p = _
  rw [hd.fderiv]
  rfl

theorem square_shift (hρ : ContDiff ℝ ∞ ρ) (i j : Fin N) (k : Fin 3) (V W : Configuration N) :
    angular (angular (fun U => ρ (U-W)) i j k) i j k V =
      D (direction i j k V) (D (direction i j k V) ρ) (V-W) +
      D (direction i j k (direction i j k V)) ρ (V-W) := by
  have hd : ContDiff ℝ ∞ (fun U => ρ (U-W)) := hρ.comp (contDiff_id.sub contDiff_const)
  rw [square hd,shift hρ,shift (smooth_D hρ _),shift hρ]

end KacAngular

/-- The source derivative formula for the angular square of a convolution. -/
theorem angular_sq_roundMollify (hi : Integrable g) (n : ℕ) (i j : Fin N) (k : Fin 3)
    (V : Configuration N) :
    Integrable (fun W => angular (angular (fun Y => roundBump n (V-Y)) i j k) i j k W * g W) ∧
    angular (angular (roundMollify n g) i j k) i j k V =
      ∫ W, angular (angular (fun Y => roundBump n (V-Y)) i j k) i j k W * g W := by
  let p := direction i j k V
  let q := direction i j k p
  have hs := roundBump_smooth (N := N) n
  have hk := roundBump_compact (N := N) n
  have hp := smooth_D hs p
  have hpk : HasCompactSupport (D p (roundBump n)) := hk.fderiv_apply ℝ p
  have h1 := convolve_integrable (smooth_D hp p) (hpk.fderiv_apply ℝ p) hi V
  have h2 := convolve_integrable (smooth_D hs q) (hk.fderiv_apply ℝ q) hi V
  simp_rw [← angular_sq_translate hs (particleGradient_roundBump n),square_shift hs,add_mul]
  refine ⟨h1.add h2, ?_⟩
  rw [integral_add h1 h2,square (roundMollify_smooth hi.locallyIntegrable n)]
  change D p (D p (convolve (roundBump n) g)) V + D q (convolve (roundBump n) g) V = _
  rw [convolve_D hs hk hi p,convolve_D hp hpk hi p,convolve_D hs hk hi q]
  rfl

end FengWangKac
