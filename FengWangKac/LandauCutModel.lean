import FengWangKac.LandauCutKernel

/-! # A concrete three-direction scheme for the regularized Coulomb matrix -/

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

def scale (ε R : ℝ) (x w : Velocity) :=
  bernsteinCutoff R x * √(6 * size (2*R) * scalar ε (x-w))

def jumpField (ε R : ℝ) (i : Fin 3) (z : Velocity × Velocity) :=
  scale ε R z.2 z.1 • Rotation.rot i (z.2-z.1)

theorem scale_sq (he : 0 < ε) (hr : 0 < R) (x w : Velocity) :
    scale ε R x w ^ 2 = bernsteinCutoff R x ^ 2 * (6 * size (2*R) * scalar ε (x-w)) := by
  have hs := size_pos (show 0 < 2*R by positivity)
  have hp := scalar_pos he (x-w)
  rw [scale,mul_pow,Real.sq_sqrt (by positivity)]

theorem jump_smooth (he : 0 < ε) (hr : 0 < R) (i : Fin 3) :
    ContDiff ℝ ∞ (jumpField ε R i) := by
  have hs := size_pos (show 0 < 2*R by positivity)
  have hd : ContDiff ℝ ∞ (fun z : Velocity × Velocity => z.2-z.1) :=
    contDiff_snd.sub contDiff_fst
  have hp (z : Velocity × Velocity) : 6 * size (2*R) * scalar ε (z.2-z.1) ≠ 0 := by
    have := scalar_pos he (z.2-z.1)
    positivity
  exact (((bernsteinCutoff_smooth R).comp contDiff_snd).mul
    ((contDiff_const.mul ((scalar_smooth he).comp hd)).sqrt hp)).smul
      ((Rotation.rot_smooth i).comp hd)

theorem cutoff_zero (hr : 0 < R) (hx : 2*R < ‖x‖) : bernsteinCutoff R x = 0 := by
  by_contra hh
  have ha := bernsteinCutoff_support hr (show x ∈ Function.support (bernsteinCutoff R) from hh)
  exact hx.not_ge (by simpa using ha)

def model (he : 0 < ε) (hr : 0 < R) : Model (2*R) where
  law := law (by positivity)
  field := jumpField ε R
  regular := jump_smooth he hr
  stationary := by
    intro i w x hx
    simp [jumpField,scale,cutoff_zero hr hx]
  source x := 8*π * bernsteinCutoff R x ^ 2
  smooth := contDiff_const.mul ((bernsteinCutoff_smooth R).pow 2)
  support := by
    intro x hx
    simp [cutoff_zero hr hx]
  range x := ⟨by positivity,mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (bernsteinCutoff_range R x).1 (bernsteinCutoff_range R x).2)⟩

end Cut

end Landau

end FengWangKac
