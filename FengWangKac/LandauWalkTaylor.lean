import FengWangKac.LandauWalkDirection

/-! # Quadratic Taylor control along a frozen direction -/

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
namespace Walk

variable {W : Field} {F G : Params → ℝ} {θ : Params}
variable {μ : Measure Velocity} {g₀ g₁ : Velocity → Velocity → ℝ}
variable {𝓜 : Model R}

theorem scalar_taylor {H : ℝ → ℝ} (hr : 0 ≤ r) (hc : 0 ≤ C)
    (hp : ∀ t, HasDerivAt P (Q t) t) (hq : ∀ t, HasDerivAt Q (H t) t)
    (hb : ∀ t ∈ Icc 0 r, |H t - A| ≤ C) :
    |P r - P 0 - r * Q 0 - r^2*A/2| ≤ C*r^2 := by
  have hd (t) : HasDerivAt (fun s => Q s - s*A) (H t - A) t := by
    simpa using (hq t).sub ((hasDerivAt_id' t).mul_const A)
  have hj (t) (ht : t ∈ Icc 0 r) : |Q t - Q 0 - t*A| ≤ C*r := by
    have he := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := r)
      (fun x _ => (hd x).hasDerivWithinAt)
      (fun x hx => (Real.norm_eq_abs _).trans_le (hb x (Ico_subset_Icc_self hx))) t ht
    rw [Real.norm_eq_abs,zero_mul,sub_zero,sub_zero,sub_right_comm] at he
    exact he.trans (mul_le_mul_of_nonneg_left ht.2 hc)
  have he (t) : HasDerivAt (fun s => P s - s*Q 0 - s^2*A/2) (Q t - Q 0 - t*A) t := by
    have hs := hasDerivAt_id' t
    convert ((hp t).sub (hs.mul_const (Q 0))).sub (((hs.pow 2).mul_const A).div_const 2) using 1
    ring
  have hs := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := r)
    (fun x _ => (he x).hasDerivWithinAt)
    (fun x hx => (Real.norm_eq_abs _).trans_le (hj x (Ico_subset_Icc_self hx))) r ⟨hr,le_rfl⟩
  rw [Real.norm_eq_abs] at hs
  convert hs using 1
  · congr 1; ring
  ring

theorem along (hf : ContDiff ℝ ∞ f) (x v : Velocity) (r : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • v)) (D v f (x + r • v)) r :=
  (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r (velocity_line_deriv x v r)

theorem taylor (hf : ContDiff ℝ ∞ f) (hr : 0 ≤ r) (hc : 0 ≤ C)
    (hb : ∀ s ∈ Icc 0 r, |D v (D v f) (x + s • v) - A| ≤ C) :
    |f (x + r • v) - f x - r * D v f x - r^2*A/2| ≤ C*r^2 := by
  simpa using scalar_taylor hr hc (along hf x v) (along (smooth_D hf v) x v) hb

end Walk

end Landau

end FengWangKac
