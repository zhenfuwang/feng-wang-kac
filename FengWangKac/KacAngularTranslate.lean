import FengWangKac.KacAngularBasic
import FengWangKac.BernsteinMixed

/-!
# Simultaneous rotations of a translated radial kernel

For a radial kernel the two angular derivatives in the observation and
source variables have opposite signs. To differentiate again, use that
identity to freeze the direction from the other variable and then
commute the two frozen derivatives.
-/

noncomputable section
open scoped ContDiff

namespace FengWangKac

open KacAngular Bernstein

variable {N : ℕ} {ρ : Configuration N → ℝ} {r : Configuration N → ℝ}

theorem angular_radial_zero (hr : ∀ i X, particleGradient ρ i X = r X • X i)
    (i j : Fin N) (k : Fin 3) (X : Configuration N) : angular ρ i j k X = 0 := by
  rw [angular,hr,hr,← smul_sub,map_smul,cross_self_eq_zero,smul_zero]
  rfl

namespace KacAngular

theorem left_D (h : Differentiable ℝ ρ) (i j : Fin N) (k : Fin 3)
    (V W : Configuration N) :
    angular (fun U => ρ (U - W)) i j k V = D (direction i j k V) ρ (V - W) := by
  have hd := (h (V-W)).hasFDerivAt.comp V ((hasFDerivAt_id V).sub_const W)
  change angular (ρ ∘ (fun U => id U - W)) i j k V = _
  rw [angular_eq_fderiv hd.differentiableAt,hd.fderiv]
  rfl

theorem right_D (h : Differentiable ℝ ρ) (i j : Fin N) (k : Fin 3)
    (V W : Configuration N) :
    angular (fun Y => ρ (V - Y)) i j k W = -D (direction i j k W) ρ (V - W) := by
  have hd := (h (V-W)).hasFDerivAt.comp W ((hasFDerivAt_const V W).sub (hasFDerivAt_id W))
  change angular (ρ ∘ (V - ·)) i j k W = _
  rw [angular_eq_fderiv hd.differentiableAt,hd.fderiv]
  simp [D]

theorem swap_D (h : Differentiable ℝ ρ) (hr : ∀ i X, particleGradient ρ i X = r X • X i)
    (i j : Fin N) (k : Fin 3) (V W : Configuration N) :
    D (direction i j k V) ρ (V - W) = D (direction i j k W) ρ (V - W) := by
  have he := angular_radial_zero hr i j k (V-W)
  rw [angular_eq_fderiv (h _),map_sub,map_sub] at he
  exact sub_eq_zero.mp he

end KacAngular

theorem angular_translate (hρ : Differentiable ℝ ρ)
    (hr : ∀ i X, particleGradient ρ i X = r X • X i)
    (i j : Fin N) (k : Fin 3) (V W : Configuration N) :
    angular (fun U => ρ (U - W)) i j k V = -angular (fun Y => ρ (V - Y)) i j k W := by
  rw [left_D hρ,right_D hρ,neg_neg,swap_D hρ hr]

theorem angular_sq_translate (hρ : ContDiff ℝ ∞ ρ)
    (hr : ∀ i X, particleGradient ρ i X = r X • X i)
    (i j : Fin N) (k : Fin 3) (V W : Configuration N) :
    angular (angular (fun U => ρ (U - W)) i j k) i j k V =
      angular (angular (fun Y => ρ (V - Y)) i j k) i j k W := by
  have hd := hρ.differentiable (by simp)
  have hl : angular (fun U => ρ (U - W)) i j k =
      fun U => D (direction i j k W) ρ (U-W) := by
    funext U
    rw [left_D hd,swap_D hd hr]
  have hs : angular (fun Y => ρ (V - Y)) i j k =
      fun Y => (-D (direction i j k V) ρ) (V-Y) := by
    funext Y
    rw [right_D hd,← swap_D hd hr,Pi.neg_apply]
  have hd' (U : Configuration N) := (smooth_D hρ (direction i j k U)).differentiable (by simp)
  rw [hl,hs,left_D (hd' W),right_D (hd' V).neg,D_comm hρ.contDiffAt]
  simp [D,fderiv_neg]

end FengWangKac
