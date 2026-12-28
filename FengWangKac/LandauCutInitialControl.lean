import FengWangKac.LandauCutInitialWeight

/-! # Weighted local Lipschitz control without continuity of the initial Hessian -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Cut

open Walk
variable {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ} {ι : Type*} [Fintype ι]

open InnerProductSpace

theorem initial_gradient (hf : InitialDensity a f) : Differentiable ℝ (gradient f) := by
  have he : gradient f = f • logGradient f :=
    funext (gradient_eq_density_smul_logGradient hf.differentiable hf.pos)
  rw [he]
  exact hf.differentiable.smul hf.gradient_diff

theorem initial_c1 (hf : InitialDensity a f) : ContDiff ℝ 1 f := by
  refine contDiff_one_iff_fderiv.mpr ⟨hf.differentiable,?_⟩
  simpa only [Function.comp_def,gradient,LinearIsometryEquiv.apply_symm_apply] using
    (toDual ℝ Velocity).continuous.comp (initial_gradient hf).continuous

theorem initial_local (hf : InitialDensity a f) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y, ‖y-x‖ ≤ 1 →
      ‖f y‖ ≤ C * weight m x ∧ ‖gradient f y‖ ≤ C * weight m x ∧
        ‖gradient f y - gradient f x‖ ≤ C * weight m x * ‖y-x‖ := by
  obtain ⟨A,hA,h⟩ := initial_curvature_weight hf m
  have hB := a.gradient_pos
  have hC := a.hessian_pos
  let K := A * 2^(2*m)
  have hK : 0 < K := by unfold K; positivity
  let C := K + a.L₁*K + (a.L₂+a.L₁^2)*K
  refine ⟨C,by unfold C; positivity,?_⟩
  intro x
  have hw := weight_pos m x
  have hs (y) (hy : ‖y-x‖ ≤ 1) : bracket y^2 * f y ≤ K * weight m x :=
    (h y).trans ((mul_le_mul_of_nonneg_left (weight_shift m hy) hA.le).trans_eq (mul_assoc _ _ _).symm)
  intro y hy
  have hh := hs y hy
  have hb := bracket_ge_one y
  have h₁ := hf.nonneg y
  refine ⟨?_,?_,?_⟩
  · rw [Real.norm_of_nonneg h₁]
    have hq : K ≤ C :=
      (le_add_of_nonneg_right (mul_pos hB hK).le).trans (le_add_of_nonneg_right (by positivity))
    exact (le_mul_of_one_le_left h₁ (one_le_pow₀ hb)).trans
      (hh.trans (mul_le_mul_of_nonneg_right hq hw.le))
  · rw [gradient_eq_density_smul_logGradient hf.differentiable hf.pos,norm_smul,
      Real.norm_of_nonneg h₁]
    refine (mul_le_mul_of_nonneg_left (hf.gradient_bound y) h₁).trans ?_
    have hl := (mul_le_mul_of_nonneg_right
      (le_self_pow₀ hb (by decide : (2:ℕ) ≠ 0)) h₁).trans hh
    have hq : a.L₁*K ≤ C := by unfold C; linarith [mul_pos (by positivity : 0 < a.L₂+a.L₁^2) hK]
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_left hl hB.le] :
      f y * (a.L₁*bracket y) ≤ a.L₁*K*weight m x) (mul_le_mul_of_nonneg_right hq hw.le)
  refine hf.control.lip x 1 (C * weight m x) ?_ y
    (by rwa [mem_closedBall,dist_eq_norm]) x (mem_closedBall_self zero_le_one)
  intro z hz
  rw [mem_closedBall,dist_eq_norm] at hz
  have hq : (a.L₂+a.L₁^2)*K ≤ C := le_add_of_nonneg_left (by positivity)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hs z hz) (by positivity)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hq hw.le)

end Cut

end Landau

end FengWangKac
