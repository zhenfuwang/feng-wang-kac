import FengWangKac.LandauCutPrimitive

/-! # Full spatial regularity of time primitives -/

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

theorem Spatial.primitive_word (h : Spatial (Icc s t) u) (I : Word) :
    partialD I (primitive u s t) = primitive (fun r => partialD I (u r)) s t := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    rw [cons,ih]
    funext x
    obtain ⟨hi,hd⟩ := (h.tail I).primitive_derivative x
    rw [D,hd.fderiv,ContinuousLinearMap.integral_apply hi]
    rfl

theorem Spatial.primitive_smooth (h : Spatial (Icc s t) u) : ContDiff ℝ ∞ (primitive u s t) := by
  apply smooth_of_words
  intro I
  rw [h.primitive_word]
  exact fun x => ((h.tail I).primitive_derivative x).2.differentiableAt

theorem Spatial.integrated_word (h : Spatial (Icc s t) u) (hst : s ≤ t)
    (hf : ContDiff ℝ ∞ f) (he : ∀ x, g x = f x + ∫ r in s..t, u r x)
    (I : Word) (x : Velocity) :
    partialD I g x = partialD I f x + ∫ r in s..t, partialD I (u r) x := by
  have hg : g = fun x => f x + primitive u s t x := by
    funext y
    rw [he,intervalIntegral.integral_of_le hst]
    rfl
  rw [hg,add_word hf h.primitive_smooth,h.primitive_word,intervalIntegral.integral_of_le hst]
  rfl

end Cut

end Landau

end FengWangKac
