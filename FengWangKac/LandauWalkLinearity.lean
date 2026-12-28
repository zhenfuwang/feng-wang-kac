import FengWangKac.LandauWalkJet

/-! # Linear operations on full spatial jets -/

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

theorem add_word (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (I : Word) :
    partialD I (fun x => f x + g x) = fun x => partialD I f x + partialD I g x := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    rw [cons,ih]
    exact funext (D_add ((smooth hf I).differentiable (by simp))
      ((smooth hg I).differentiable (by simp)) _)

theorem scale_word (hf : ContDiff ℝ ∞ f) (c : ℝ) (I : Word) :
    partialD I (fun x => c * f x) = fun x => c * partialD I f x := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    rw [cons,ih]
    funext x
    rw [D_mul (differentiable_const c) ((smooth hf I).differentiable (by simp))]
    simp [D]

theorem add_bundle (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (n : ℕ) (x : Velocity) :
    bundle n (fun y => f y + g y) x = bundle n f x + bundle n g x := by
  ext I
  exact congrFun (add_word hf hg I.val) x

theorem scale_bundle (hf : ContDiff ℝ ∞ f) (c : ℝ) (n : ℕ) (x : Velocity) :
    bundle n (fun y => c * f y) x = c • bundle n f x := by
  ext I
  exact congrFun (scale_word hf c I.val) x

def centered (W : Field) (f : Velocity → ℝ) (r : ℝ) (w x : Velocity) :=
  (2:ℝ)⁻¹ * (f (shift W r w x) + f (shift W (-r) w x))

theorem centered_smooth (hW : ContDiff ℝ ∞ W) (hf : ContDiff ℝ ∞ f) (r : ℝ) (w : Velocity) :
    ContDiff ℝ ∞ (centered W f r w) :=
  contDiff_const.mul ((hf.comp (shift_smooth hW r w)).add (hf.comp (shift_smooth hW (-r) w)))

theorem centered_bundle (hW : ContDiff ℝ ∞ W) (hf : ContDiff ℝ ∞ f) (r : ℝ) (w x : Velocity)
    (n : ℕ) : bundle n (centered W f r w) x = (2:ℝ)⁻¹ •
      (bundle n (f ∘ shift W r w) x + bundle n (f ∘ shift W (-r) w) x) := by
  have hp := hf.comp (shift_smooth hW r w)
  have hm := hf.comp (shift_smooth hW (-r) w)
  exact (scale_bundle (hp.add hm) _ n x).trans (congrArg ((2:ℝ)⁻¹ • ·) (add_bundle hp hm n x))

end Walk

end Landau

end FengWangKac
