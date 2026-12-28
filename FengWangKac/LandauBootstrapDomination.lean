import FengWangKac.LandauBootstrapTranslate

/-! # Common majorants for all nearby differentiated translates -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Bootstrap

open Cut
variable {U : Set ℝ} {F : ℝ → Velocity → ℝ}

def major (K : ℝ) (p q x w : Velocity) :=
  ‖p‖*‖q‖*(3*(K*2^(2*2))) * envelope x w

theorem major_int (K : ℝ) (p q x : Velocity) : Integrable (major K p q x) :=
  (envelope_int x).const_mul _

theorem dominate (hf : Decay 1 2 K f) (p q x : Velocity) :
    ∀ᵐ w ∂volume, ∀ y ∈ ball x 1, ‖⟪p,coulomb (x-w) q⟫_ℝ • fderiv ℝ f (w+(y-x))‖ ≤
      major K p q x w := by
  have hk := (hf.bounded le_rfl).nonneg
  let A := 3*(K*2^(2*2))
  have hp (w : Velocity) : 0 ≤ A*weight 2 w := by
    have := weight_pos 2 w
    unfold A
    positivity
  have hb : Bounded (fun w => A*weight 2 w) A := fun w => (abs_of_nonneg (hp w)).le
  filter_upwards [hb.kernel x p q] with w hw y hy
  rw [norm_mul,Real.norm_of_nonneg (hp w)] at hw
  rw [norm_smul]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) hw
  refine (derivative_bound hf _).trans ?_
  have h : ‖w+(y-x)-w‖ ≤ 1 := by
    rw [add_sub_cancel_left]
    rw [mem_ball,dist_eq_norm] at hy
    exact hy.le
  unfold A
  rw [mul_assoc (3:ℝ),mul_assoc K]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (weight_shift _ h) hk) (by norm_num)

theorem integral_derivative (hf : ContDiff ℝ ∞ f) (hd : Decay 1 2 K f) (p q x : Velocity) :
    Integrable (fun w => ⟪p,coulomb (x-w) q⟫_ℝ • fderiv ℝ f w) := by
  have hm : Measurable (fun w => ⟪p,coulomb (x-w) q⟫_ℝ) := by unfold coulomb; fun_prop
  refine (major_int K p q x).mono'
    (hm.smul (hf.continuous_fderiv (by simp)).measurable).aestronglyMeasurable ?_
  filter_upwards [dominate hd p q x] with w hw
  simpa using hw x (mem_ball_self zero_lt_one)

end Bootstrap

end Landau

end FengWangKac
