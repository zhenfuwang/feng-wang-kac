import FengWangKac.BoltzmannHSLwvCrop

/-! # Dual Fisher bounds and a small Maxwellian floor -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

open MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ} {i j : Fin n} {V W : Configuration n} {p : Pair} {σ e d : Direction}
variable {F G H : Configuration n → ℝ} {x y z : State n} {C : Set (State n)}
variable {b : Angular} {γ ε δ Λ c h s t a r M K L : ℝ}

variable {τ u ν₀ l D : ℝ} {β : ℝ → ℝ}
variable {f g q : C(Direction, ℝ)} {R : Orthogonal}

variable {P : ℝ → SphereOperator} {ξ η v w u₀ : Velocity}
variable {A : Velocity →L[ℝ] Velocity} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {α β₀ : ℝ} {π₀ : Equiv.Perm (Fin n)}

namespace Marginal
open LongTime KacFisherPropagation

variable {k : ℕ} {ι : Fin k ↪ Fin n} {i₀ j₀ : Fin k} {X₀ Y₀ : Configuration k}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : Configuration n → Velocity}
variable {C₀ A₀ I : ℝ} {f₀ : Velocity → ℝ}

variable {Z : ∀ n, ℝ → State n} {φ ψ : ℕ → ℕ}
variable {U : ∀ k, ℝ → Configuration k → ℝ}

open Continuation.Viscosity Sums

variable {A₁ : ∀ k, Configuration k → ℝ}

open Appendix Fisher Fisher.LocalCap
variable {f₁ g₁ j₁ d₁ : Velocity → ℝ}

theorem directional (hf : LogSlice f₁ c C₀ a A₀ L) (v z : Velocity) :
    fderiv ℝ f₁ v z = f₁ v * ⟪logGradient f₁ v,z⟫_ℝ := by
  have h : (fun x => exp (logDensity f₁ x)) = f₁ := funext fun x => exp_log (hf.density.pos x)
  have hd := (hf.logControl.diff v).hasFDerivAt.exp.fderiv
  rw [h] at hd
  rw [hd,ContinuousLinearMap.smul_apply,smul_eq_mul,
    show exp (logDensity f₁ v) = f₁ v from congrFun h v,
    show ⟪logGradient f₁ v,z⟫_ℝ = fderiv ℝ (logDensity f₁) v z from
      Regularized.Transport.representative_eval _ _]

theorem fisher_dual (hf : LogSlice f₁ c C₀ a A₀ L) (v z : Velocity) :
    2 * fderiv ℝ f₁ v z ≤ ‖z‖^2 * f₁ v + FisherAt f₁ v := by
  have h := mul_nonneg (hf.density.pos v).le (sq_nonneg ‖logGradient f₁ v - z‖)
  rw [norm_sub_sq_real] at h
  rw [directional hf,FisherAt]
  linarith only [h]

theorem fisher_from_dual (hf : LogSlice f₁ c C₀ a A₀ L)
    (he : Expected volume j₁ K)
    (hj : ∀ v z, 2 * fderiv ℝ f₁ v z ≤ ‖z‖^2 * f₁ v + j₁ v) :
    Fisher.information f₁ ≤ K := by
  rw [← fisherAt_integral hf]
  refine (integral_mono (fisherAt_int hf) he.integrable ?_).trans he.le
  intro v
  have h := hj v (logGradient f₁ v)
  rw [directional hf,real_inner_self_eq_norm_sq] at h
  rw [FisherAt]
  linarith only [h]

def floored (m : ℕ) (f : Velocity → ℝ) (v : Velocity) :=
  localize m (mollifyOne m f) v + scale m * thermal 1 0 v

theorem floored_smooth (hf : Density f₁) (m : ℕ) : ContDiff ℝ 2 (floored m f₁) :=
  (localize_smooth (mollifyOne_smooth hf _) _).add (contDiff_const.mul thermal_input.smooth)

theorem floored_pos (hf : Density f₁) (m : ℕ) (v : Velocity) : 0 < floored m f₁ v :=
  add_pos_of_nonneg_of_pos (localize_range (mollifyOne_nonneg hf _) _ _).1
    (mul_pos (scale_pos _) (thermal_input.density.pos _))

theorem floored_int (hf : Density f₁) (m : ℕ) : Integrable (floored m f₁) :=
  ((localize_smooth (mollifyOne_smooth hf _) _).continuous.integrable_of_hasCompactSupport
    (localize_compact _ _)).add (thermal_input.density.integrable.const_mul _)

theorem floored_budget (hf : Density f₁) (hI : 0 ≤ I)
    (hj : ParticleFisherBound (tensorDensity (N := 1) f₁) I) (m : ℕ)
    (hK : ∀ v z, ‖fderiv ℝ (crop m) v z‖ ≤ K * ‖z‖) :
    ∃ J, Expected volume J (2*I^2 + 8*K^2 + Fisher.information (thermal 1 0)) ∧
      ∀ v z, 2 * fderiv ℝ (floored m f₁) v z ≤ ‖z‖^2 * floored m f₁ v + J v := by
  obtain ⟨J,he,hy⟩ := mollifyOne_budget hf hI hj m
  have ha : Expected volume (mollifyOne m f₁) 1 :=
    ⟨mollifyOne_int hf _,(mollifyOne_mass hf _).le⟩
  have hs := thermal_input.slice
  have hd : Expected volume (FisherAt (thermal 1 0)) (Fisher.information (thermal 1 0)) :=
    ⟨fisherAt_int hs,(fisherAt_integral hs).le⟩
  have h₀ := (integral_nonneg (fisherAt_pos hs.density)).trans hd.le
  have hx := (he.scale zero_le_two).add (ha.scale (show 0 ≤ 8*K^2 by positivity))
  refine ⟨_,(hx.add (hd.scale (scale_pos m).le)).trans ?_,fun v z => ?_⟩
  · rw [mul_one]
    exact add_le_add le_rfl (mul_le_of_le_one_left h₀ (div_le_one_of_le₀ (by simp) (by positivity)))
  have hl := localize_budget (mollifyOne_smooth hf m) (mollifyOne_nonneg hf m) hy m hK v z
  have hq := mul_le_mul_of_nonneg_left (fisher_dual hs v z) (scale_pos m).le
  have h₁ := (localize_smooth (mollifyOne_smooth hf m) m).differentiable (by norm_num) v
  have h₂ := thermal_input.smooth.differentiable (by norm_num) v
  have h₃ := h₁.hasFDerivAt.add ((h₂.hasFDerivAt).const_mul (scale m))
  unfold floored
  have h₄ := congrArg (fun D : Velocity →L[ℝ] ℝ => D z) h₃.fderiv
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul] at h₄
  change fderiv ℝ (fun x => localize m (mollifyOne m f₁) x + scale m * thermal 1 0 x) v z = _ at h₄
  rw [h₄]
  linarith only [hl,hq]

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
