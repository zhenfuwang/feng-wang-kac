import FengWangKac.LandauCutInitialControl

/-! # Uniform second-order decay of the smoothed initial profiles -/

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

open SmoothProfile

theorem decay_two (hf : ContDiff ℝ ∞ f)
    (h : ∀ x, ‖f x‖ ≤ C*weight m₀ x ∧ ‖gradient f x‖ ≤ C*weight m₀ x ∧
      ‖fderiv ℝ (gradient f) x‖ ≤ C*weight m₀ x) : Decay 2 m₀ C f := by
  intro I hi x
  match I with
  | [] => exact (h x).1
  | [i] =>
    rw [cons,nil,← gradient_inner]
    exact (abs_real_inner_le_norm _ _).trans (by rw [norm_basis,mul_one]; exact (h x).2.1)
  | [i,j] =>
    have he : D (basis j) f = fun y => ⟪gradient f y,basis j⟫_ℝ :=
      funext fun y => (gradient_inner _ _ _).symm
    rw [cons,cons,nil,he,D_inner_const ((smooth_gradient hf).differentiable (by simp) x)]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_basis,mul_one,D]
    exact ((fderiv ℝ (gradient f) x).le_opNorm _).trans
      (by rw [norm_basis,mul_one]; exact (h x).2.2)
  | _::_::_::_ => simp at hi

theorem average_decay (hf : Admissible a f) (m : ℕ) :
    ∃ A > (0:ℝ), ∀ n, Decay 2 m A (average n f) := by
  obtain ⟨C,hC,h⟩ := initial_local hf m
  have hM := derivativeMass_nonneg
  have hg := (InitialBernstein.gradient_continuous hf.toInitialControl)
  refine ⟨C+derivativeMass*C,by positivity,?_⟩
  intro n
  refine decay_two (average_smooth hf.continuous n) fun x => ?_
  have hw := weight_pos m x
  have he := mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (mul_nonneg hM hC.le) : C ≤ C+derivativeMass*C) hw.le
  have hl (y) (hy : ‖y‖ ≤ 1) := h x _ ((shift_le n x y hy).trans (SmoothProfile.radius_le n))
  rw [gradient_average (initial_c1 hf)]
  refine ⟨?_,?_,?_⟩
  · refine le_trans ?_ he
    simpa using average_dist_le hf.continuous n x 0 (C*weight m x)
      (fun y hy => by rw [sub_zero]; exact (hl y hy).1)
  · refine le_trans ?_ he
    simpa using average_dist_le hg n x 0 (C*weight m x)
      (fun y hy => by rw [sub_zero]; exact (hl y hy).2.1)
  · have hh := derivative_error hg n x 0 (mul_pos hC hw).le (fun y hy => by
      rw [ContinuousLinearMap.zero_apply,sub_zero]
      exact (hl y hy).2.2.trans (mul_le_mul_of_nonneg_left (shift_le n x y hy) (by positivity)))
    rw [sub_zero,← mul_assoc] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) hw.le)

end Cut

end Landau

end FengWangKac
