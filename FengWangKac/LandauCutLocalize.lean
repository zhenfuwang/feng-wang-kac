import FengWangKac.LandauCutMultiplier

/-! # Split a differentiated coefficient into a nearby density and a smooth far kernel -/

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

def inside (r : ℝ) (f : Velocity → ℝ) (y : Velocity) := bernsteinCutoff (2*r) y * f y

def outside (r : ℝ) (f : Velocity → ℝ) (y : Velocity) := (1-bernsteinCutoff (2*r) y) * f y

theorem supported_inside (hs : Supported f R) (r : ℝ) : Supported (inside r f) R := by
  intro w hw
  simp [inside,hs w hw]

theorem smooth_inside (hf : ContDiff ℝ ∞ f) (r : ℝ) : ContDiff ℝ ∞ (inside r f) :=
  (bernsteinCutoff_smooth _).mul hf

theorem split_entry (he : 0 < ε) (hR : 0 < R) (hs : Supported f R)
    (hf : ContDiff ℝ ∞ f) (r : ℝ) (i j : Fin 3) (I : Word) (x : Velocity) :
    partialD I (entry ε f i j) x = partialD I (entry ε (inside r f) i j) x +
      convolve (partialD I (kernel ε (basis i) (basis j))) (outside r f) x := by
  have hg := kernel_smooth he (basis i) (basis j)
  rw [entry,entry,convolve_word hR hs hf.continuous hg,
    convolve_word hR (supported_inside hs r) (smooth_inside hf _).continuous hg]
  exact convolve_split hs hf.continuous (smooth hg I).continuous (bernsteinCutoff_smooth _).continuous _

theorem separated (hr : 1 ≤ r) (hx : ‖x‖ ≤ r) (hy : outside r f y ≠ 0) : 1 ≤ ‖x-y‖ := by
  have he : 2*r < ‖y‖ := by
    by_contra! h
    have ht : 0 < 2*r := by linarith
    exact hy (by simp [outside,bernsteinCutoff_one ht h])
  linarith [norm_sub_norm_le y x,norm_sub_rev y x]

theorem outside_le (r : ℝ) (f : Velocity → ℝ) (y : Velocity) : |outside r f y| ≤ |f y| := by
  have hh := bernsteinCutoff_range (2*r) y
  rw [outside,abs_mul,abs_of_nonneg (sub_nonneg.mpr hh.2)]
  exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hh.1)

end Cut

end Landau

end FengWangKac
