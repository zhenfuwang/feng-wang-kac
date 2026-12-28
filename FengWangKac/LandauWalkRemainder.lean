import FengWangKac.LandauWalkCentered

/-! # Uniform first-order consistency of a paired spatial sample -/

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

def thirdCost (K L : ℝ) := 3 * secondCost K L * L

def test (W : Field) (f : Velocity → ℝ) (w x : Velocity) :=
  f w * D (W (w,x)) (D (W (w,x)) f) x / 2

theorem center_error (hf : ContDiff ℝ ∞ f) (hk : Bounds 3 f K)
    (hw : ‖W (w,x)‖ ≤ L) (hr : 0 ≤ r) :
    |centered W f r w x - f x - r^2*D (W (w,x)) (D (W (w,x)) f) x/2| ≤
      (thirdCost K L * r)*r^2 := by
  have hL := (norm_nonneg _).trans hw
  have hK := hk.size
  apply centered_taylor hf hr (by unfold thirdCost secondCost; positivity)
  intro y hy
  let v := W (w,x)
  have hh := ((hk.direction hf v).direction (smooth_D hf v) v).lip
    (smooth_D (smooth_D hf v) v) (I := []) (by simp) y x
  refine hh.trans ((mul_le_mul_of_nonneg_left hy (by positivity)).trans ?_)
  calc
    _ = thirdCost K ‖v‖ * r := by unfold thirdCost secondCost v; ring
    _ ≤ thirdCost K L * r := by
      unfold thirdCost secondCost v
      gcongr

theorem sample_error (hf : Data R B f) (hk : Bounds 3 f K) (hw : ‖W (w,x)‖ ≤ L)
    (hd : 0 < δ) :
    |(sample W δ f w x - f x)/δ - test W f w x| ≤ thirdCost K L * √(δ*B) * B := by
  have hL := (norm_nonneg _).trans hw
  have hK := hk.size
  have hB := (hf.nonneg w).trans (hf.range w).2
  have hl : 0 ≤ thirdCost K L := by unfold thirdCost secondCost; positivity
  have ha := center_error hf.smooth hk hw (r := amplitude δ f w) (Real.sqrt_nonneg _)
  rw [amp_sq hf hd.le] at ha
  have he : amplitude δ f w ≤ √(δ*B) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hf.range w).2 hd.le)
  rw [div_sub' hd.ne',abs_div,abs_of_pos hd,div_le_iff₀ hd]
  rw [show (sample W δ f w x - f x) - δ * test W f w x =
    centered W f (amplitude δ f w) w x - f x -
      δ*f w*D (W (w,x)) (D (W (w,x)) f) x/2 by unfold sample test;ring]
  have hn := hf.nonneg w
  refine ha.trans ?_
  calc
    _ ≤ thirdCost K L * √(δ*B) * (δ*B) := by gcongr; exact (hf.range w).2
    _ = _ := by ring

end Walk

end Landau

end FengWangKac
