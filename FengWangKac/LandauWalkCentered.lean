import FengWangKac.LandauWalkTaylor

/-! # Cancellation of the first variation and the factor one half -/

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

theorem negative (v : Velocity) (f : Velocity → ℝ) : D (-v) f = fun x => -D v f x := by
  funext x
  simp [D]

theorem twice_negative (v : Velocity) (f : Velocity → ℝ) : D (-v) (D (-v) f) = D v (D v f) := by
  rw [negative,negative]
  funext x
  simp [D]
  rfl

theorem centered_taylor (hf : ContDiff ℝ ∞ f) (hr : 0 ≤ r) (hc : 0 ≤ C)
    (hb : ∀ y, ‖y-x‖ ≤ r*‖W (w,x)‖ → |D (W (w,x)) (D (W (w,x)) f) y - A| ≤ C) :
    |centered W f r w x - f x - r^2*A/2| ≤ C*r^2 := by
  let v := W (w,x)
  have hp : ∀ s ∈ Icc 0 r, |D v (D v f) (x+s • v) - A| ≤ C := by
    intro s hs
    apply hb
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
    exact mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
  have hm : ∀ s ∈ Icc 0 r, |D (-v) (D (-v) f) (x+s • (-v)) - A| ≤ C := by
    intro s hs
    rw [twice_negative]
    apply hb
    rw [add_sub_cancel_left,norm_smul,norm_neg,Real.norm_eq_abs,abs_of_nonneg hs.1]
    exact mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
  have hu := abs_le.mp (taylor hf hr hc hp)
  have hl := abs_le.mp (taylor hf hr hc hm)
  rw [negative,smul_neg] at hl
  change |(2:ℝ)⁻¹ * (f (x + r • v) + f (x + (-r) • v)) - f x - r^2*A/2| ≤ _
  rw [neg_smul,abs_le]
  constructor <;> linarith

def secondCost (K L : ℝ) := 3*(3*K*L)*L

theorem second_bound (hf : ContDiff ℝ ∞ f) (hk : Bounds 2 f K) (hv : ‖v‖ ≤ L)
    (x : Velocity) : |D v (D v f) x| ≤ secondCost K L := by
  have hc := hk.size
  refine (((hk.direction hf v).direction (smooth_D hf v) v) [] (by simp) x).trans ?_
  have hl := (norm_nonneg _).trans hv
  unfold secondCost
  gcongr

theorem center_difference (hf : ContDiff ℝ ∞ f) (hk : Bounds 2 f K)
    (hw : ‖W (w,x)‖ ≤ L) (hr : 0 ≤ r) :
    |centered W f r w x - f x| ≤ secondCost K L * r^2 := by
  have he (y) := second_bound hf hk hw y
  have hc := (abs_nonneg _).trans (he x)
  simpa using centered_taylor (A := 0) (W := W) (w := w) (x := x) hf hr hc
    (fun y _ => by simpa using he y)

end Walk

end Landau

end FengWangKac
