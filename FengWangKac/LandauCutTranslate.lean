import FengWangKac.LandauCutEllipticity

/-! # Spatial derivatives of translated kernels with a continuous density factor -/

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

theorem translate (hg : ContDiff ℝ ∞ g) (I : Word) (w : Velocity) :
    partialD I (fun x => g (x-w)) = fun x => partialD I g (x-w) := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    rw [cons,ih]
    funext x
    have he := ((smooth hg I).differentiable (by simp) (x-w)).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const w)
    change fderiv ℝ (partialD I g ∘ fun y => id y - w) x (basis i) = _
    rw [he.fderiv]
    rfl

def product (g f : Velocity → ℝ) (w x : Velocity) := g (x-w)*f w

theorem product_word (hg : ContDiff ℝ ∞ g) (I : Word) (f : Velocity → ℝ) (w : Velocity) :
    partialD I (product g f w) = product (partialD I g) f w := by
  have h : ContDiff ℝ ∞ (fun x => g (x-w)) := hg.comp (contDiff_id.sub contDiff_const)
  have he : product g f w = fun x => f w * g (x-w) := funext fun _ => mul_comm _ _
  rw [he,scale_word h,translate hg]
  exact funext fun _ => mul_comm _ _

theorem product_family (hg : ContDiff ℝ ∞ g) (hf : Continuous f) : Family (product g f) where
  regular w := (hg.comp (contDiff_id.sub contDiff_const)).mul contDiff_const
  joint I := by
    simp_rw [product_word hg I]
    exact ((smooth hg I).continuous.comp (continuous_snd.sub continuous_fst)).mul
      (hf.comp continuous_fst)

def convolve (g f : Velocity → ℝ) (x : Velocity) := ∫ w, g (x-w) * f w

theorem convolve_mean (hr : 0 < R) (hs : Supported f R) (g : Velocity → ℝ) :
    convolve g f = mean (law hr) (product g (fun y => size R * f y)) := by
  funext x
  have hh : Supported (fun w => g (x-w)*f w) R := by
    intro w hw
    simp [hs w hw]
  rw [convolve,← law_full hr hh,mean]
  exact integral_congr_ae (ae_of_all _ fun w => by unfold product; ring)

end Cut

end Landau

end FengWangKac
