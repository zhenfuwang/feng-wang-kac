import FengWangKac.LandauBootstrapAlgebra

/-! # Translate the density while keeping the Coulomb singularity fixed -/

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

def potential (p q : Velocity) (f : Velocity → ℝ) (x : Velocity) := landauBilinear f x p q

theorem potential_shift (p q x y : Velocity) (f : Velocity → ℝ) :
    potential p q f y = ∫ w, ⟪p,coulomb (x-w) q⟫_ℝ * f (w+(y-x)) := by
  rw [potential,landauBilinear,← integral_add_right_eq_self
    (fun w => ⟪p,coulomb (y-w) q⟫_ℝ * f w) (y-x)]
  exact integral_congr_ae (ae_of_all _ fun w => by dsimp only; rw [show y-(w+(y-x)) = x-w by abel])

theorem shifted_bound (hf : Bounded f K) (hy : y ∈ closedBall x 1) :
    Bounded (fun w => f (w+(y-x))) (K * 2^(2*2)) := by
  rw [mem_closedBall,dist_eq_norm] at hy
  intro w
  simp only
  rw [mul_assoc]
  exact (hf _).trans (mul_le_mul_of_nonneg_left
    (weight_shift 2 (by rwa [add_sub_cancel_left])) hf.nonneg)

theorem derivative_bound (hf : Decay 1 2 K f) (w : Velocity) :
    ‖fderiv ℝ f w‖ ≤ 3*(K*weight 2 w) :=
  Sharp.Common.operator_bound ((abs_nonneg _).trans (hf [] (by simp) w))
    fun i => hf [i] le_rfl w

theorem translated_derivative (hf : Differentiable ℝ f) (p q x w y : Velocity) :
    HasFDerivAt (fun z => ⟪p,coulomb (x-w) q⟫_ℝ * f (w+(z-x)))
      (⟪p,coulomb (x-w) q⟫_ℝ • fderiv ℝ f (w+(y-x))) y := by
  have h := (((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x).const_add w)
  simpa only [Function.comp_def,id_eq,ContinuousLinearMap.comp_id] using
    ((hf (w+(y-x))).hasFDerivAt.comp y h).const_mul ⟪p,coulomb (x-w) q⟫_ℝ

end Bootstrap

end Landau

end FengWangKac
