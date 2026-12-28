import FengWangKac.LandauCutTimeJet

/-! # Time evolution of the full squared spatial derivative tensor -/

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

def squareRate (n : ℕ) (f g : Velocity → ℝ) (x : Velocity) :=
  ∑ I : Fin n → Fin 3, 2*orderedD I f x * orderedD I g x

theorem square_smooth (n : ℕ) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (orderedSquare n f) :=
  ContDiff.sum fun i _ => (orderedD_smooth hf i).pow 2

theorem Spatial.square {U : Set ℝ} (h : Spatial U u) (n : ℕ) :
    Spatial U (fun t => orderedSquare n (u t)) := by
  change Spatial U (fun t x => ∑ I : Fin n → Fin 3, orderedD I (u t) x^2)
  simp only [sq]
  exact Spatial.sum (F := fun i : Fin n → Fin 3 => fun t x =>
    orderedD i (u t) x * orderedD i (u t) x)
    (fun i => (h.tail (List.ofFn i)).mul (h.tail (List.ofFn i)))

theorem Solution.square_time (hu : Solution ε R B T f u τ)
    (ht : t ∈ Icc 0 τ) (n : ℕ) (x : Velocity) :
    HasDerivWithinAt (fun r => orderedSquare n (u r) x)
      (squareRate n (u t) (rhs ε R (u t)) x) (Icc 0 τ) t := by
  unfold orderedSquare squareRate orderedD
  refine HasDerivWithinAt.fun_sum fun I _ => ?_
  simpa using (hu.jet_time ht (List.ofFn I) x).pow 2

end Cut

end Landau

end FengWangKac
