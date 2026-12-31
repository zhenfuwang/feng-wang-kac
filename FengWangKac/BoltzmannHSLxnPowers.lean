import FengWangKac.BoltzmannHSLxnBridge

/-! # Mixed products by smooth perturbation of positive projections -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Transport
open MeasureTheory
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type} {Ω : Type} [MeasurableSpace Ω]
variable {K L M T R C D ε η δ r s t u : ℝ} {y z v w : E}

variable {k : ℕ} {A : Coordinates H (Fin k → ℝ)}
open Continuation.Viscosity Continuation.Viscosity.Comparison
variable {F G : (Fin k → ℝ) → ℝ} {X : Cloud A Ω T C}
variable {y₀ z₀ c : Fin k → ℝ} {ψ : ℝ → ℝ}

open Finset

def polar (j : Fin k) (c : Fin k → ℝ) (n : ℕ) (t : ℝ) (y : Fin k → ℝ) :=
  y j * ∑ i ∈ range (n+1), (sumTest c y + t*y j)^i * (sumTest c y)^(n+1-1-i)

theorem polar_sm (j : Fin k) (c : Fin k → ℝ) (n : ℕ) :
    ContDiff ℝ 1 (Function.uncurry (polar j c n)) := by
  unfold Function.uncurry polar
  have hh := sumTest_contDiff c
  fun_prop

theorem polar_zero (j : Fin k) (c y : Fin k → ℝ) (n : ℕ) :
    polar j c n 0 y = y j * (((n:ℝ)+1) * (sumTest c y)^n) := by
  simp only [polar,zero_mul,add_zero]
  rw [geom_sum₂_self]
  simp

theorem polar_shift (j : Fin k) (c y : Fin k → ℝ) (n : ℕ) (ht : 0 < t) :
    polar j c n t y =
      t⁻¹ * ((sumTest c y+t*y j)^(n+1) - (sumTest c y)^(n+1)) := by
  have hh := (Commute.all (sumTest c y + t*y j) (sumTest c y)).mul_geom_sum₂ (n+1)
  rw [add_sub_cancel_left] at hh
  unfold polar
  rw [← hh]
  field_simp

theorem Cloud.Stable.coordinate (hf : X.Stable F) (hX : X.Bounded R D) (j : Fin k) :
    X.Stable (fun y => F y * y j) := by
  refine ⟨hf.regular.mul (contDiff_apply ℝ ℝ j),fun c hc n => ?_⟩
  have hu (t : ℝ) (ht : 0 < t) : X.Good (fun y => F y * polar j c n t y) := by
    have hh := hf.weighted (fun i => c i + if i = j then t else 0)
      (fun i => add_nonneg (hc i) (by split <;> positivity)) (n+1)
    simp_rw [sumTest_perturb] at hh
    convert (hh.sub (hf.weighted c hc (n+1)) hX).scale t⁻¹ using 1
    funext y
    rw [polar_shift j c y n ht]
    ring
  have hd := hX.perturb (U := fun t y => F y * polar j c n t y)
    ((hf.regular.comp contDiff_snd).mul (polar_sm j c n)) hu
  convert hd.scale ((n:ℝ)+1)⁻¹ using 1
  funext y
  simp only [polar_zero]
  field_simp

end Transport
end FengWangKac.Boltzmann
