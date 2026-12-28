import FengWangKac.LandauCutFrame

/-! # Quadratic scaling of convolved Coulomb forms -/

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

theorem homogeneous (hc : 0 < c) (z p : Velocity) :
    ⟪p,coulomb (c • z) p⟫_ℝ = c⁻¹ * ⟪p,coulomb z p⟫_ℝ := by
  rw [coulomb_quadratic,coulomb_quadratic]
  have he : cross (c • z) p = c • cross z p := map_smul (cross.flip p) c z
  rw [he,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hc,mul_pow,mul_pow,mul_div_mul_comm]
  field_simp

theorem dilation (hc : 0 < c) (f : Velocity → ℝ) (x p : Velocity) :
    landauQuadratic f x p = c^2 * landauQuadratic (fun y => f (c • y)) (c⁻¹ • x) p := by
  let g := fun w => ⟪p,coulomb (x-w) p⟫_ℝ * f w
  have h := Measure.integral_comp_smul_of_nonneg volume g c (hR := hc.le)
  have he (y : Velocity) : g (c • y) =
      c⁻¹ * (⟪p,coulomb (c⁻¹ • x - y) p⟫_ℝ * f (c • y)) := by
    rw [← mul_assoc,← homogeneous hc,smul_sub,smul_inv_smul₀ hc.ne']
  simp_rw [he] at h
  rw [integral_const_mul,smul_eq_mul] at h
  have hd : Module.finrank ℝ Velocity = 3 := by simp [Velocity]
  rw [hd] at h
  change _ = c^2 * landauQuadratic (fun y => f (c • y)) (c⁻¹ • x) p
  calc
    _ = c^3 * ((c^3)⁻¹ * ∫ w, g w) := (mul_inv_cancel_left₀ (by positivity) _).symm
    _ = _ := by rw [← h,← mul_assoc];unfold landauQuadratic;field_simp

end Cut

end Landau

end FengWangKac
