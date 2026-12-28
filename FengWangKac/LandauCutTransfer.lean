import FengWangKac.LandauCutConvolution

/-! # Move all but one derivative off the singular kernel -/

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

theorem transfer (hs : Supported f R) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i : Fin 3) : convolve (D (basis i) g) f = convolve g (D (basis i) f) := by
  funext x
  let G := fun w => g (x-w)
  have hd := hg.differentiable (by simp)
  have hd' : Differentiable ℝ G := hd.comp ((differentiable_const x).sub differentiable_id)
  have he (w) : fderiv ℝ G w (basis i) = -D (basis i) g (x-w) := by
    have h := (hd (x-w)).hasFDerivAt.comp w
      ((hasFDerivAt_const (𝕜 := ℝ) x w).sub (hasFDerivAt_id w))
    change fderiv ℝ (g ∘ HSub.hSub x) w (basis i) = _
    rw [h.fderiv]
    simp [D]
  have hi {b l : Velocity → ℝ} (hb : Supported b R) (h : Continuous b) (hc : Continuous l) :
      Integrable (fun w => b w*l (x-w)) := by
    simpa only [mul_comm] using convolve_int hb h hc x
  have h₁ : Integrable (fun w => f w * fderiv ℝ G w (basis i)) := by
    simp_rw [he,mul_neg]
    exact (hi hs hf.continuous (smooth_D hg _).continuous).neg
  have H := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := f) (g := G) (v := basis i)
    (hi (hs.word [i]) (smooth hf [i]).continuous hg.continuous)
    h₁ (hi hs hf.continuous hg.continuous) (hf.differentiable (by simp)) hd'
  simp_rw [he,mul_neg,integral_neg,neg_inj] at H
  simpa only [convolve,G,D,mul_comm] using H

theorem transfer_all (hs : Supported f R) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (I : Word) :
    convolve (partialD I g) f = convolve g (partialD I f) := by
  induction I generalizing f with
  | nil => rfl
  | cons i I ih =>
    rw [cons,transfer hs hf (smooth hg I),ih (f := D (basis i) f)
      (hs.word [i]) (smooth_D hf _),commute hf,cons]

theorem transfer_except_one (hr : 0 < R) (hs : Supported f R) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (i : Fin 3) (I : Word) :
    partialD (i::I) (convolve g f) = convolve (D (basis i) g) (partialD I f) := by
  rw [convolve_word hr hs hf.continuous hg,cons,← commute hg,transfer_all hs hf (smooth_D hg _)]

end Cut

end Landau

end FengWangKac
