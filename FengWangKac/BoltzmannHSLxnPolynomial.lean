import FengWangKac.BoltzmannHSLxnPowers

/-! # Primitive polynomial multipliers in one observable -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Transport
open MeasureTheory
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type} {Ω : Type} [MeasurableSpace Ω]
variable {K L M T R C D ε η δ r s t u : ℝ} {y z v w : E}

variable {k : ℕ} {A : Coordinates H (Fin k → ℝ)}
open Continuation.Viscosity Continuation.Viscosity.Comparison
variable {F G : (Fin k → ℝ) → ℝ} {X : Cloud A Ω T C}
variable {y₀ z₀ c : Fin k → ℝ} {ψ : ℝ → ℝ}


theorem Cloud.Stable.power (hf : X.Stable F) (hX : X.Bounded R D) (j : Fin k) (n : ℕ) :
    X.Stable (fun y => F y * y j ^ n) := by
  induction n with
  | zero => simpa using hf
  | succ n ih => simpa only [pow_succ,mul_assoc] using ih.coordinate hX j

theorem Cloud.Stable.primitive_mul (hf : X.Stable F) (hX : X.Bounded R D)
    (j : Fin k) (p : Polynomial ℝ) :
    X.Stable (fun y => F y * Comparison.primitive (fun x => p.eval x) (y j)) := by
  induction p using Polynomial.induction_on' with
  | add p q hi hj =>
    simp_rw [Polynomial.eval_add,primitive_add p.continuous q.continuous,mul_add]
    exact hi.add hj hX
  | monomial n a =>
    simp_rw [Polynomial.eval_monomial,primitive_monomial]
    convert (hf.power hX j (n+1)).scale (a/((n:ℝ)+1)) using 1
    funext y
    ring

theorem Cloud.Stable.primitive_add_mul (hf : X.Stable F) (hX : X.Bounded R D)
    (j : Fin k) (p : Polynomial ℝ) (b : ℝ) :
    X.Stable (fun y => F y * (Comparison.primitive (fun x => p.eval x) (y j) + b)) := by
  convert (hf.primitive_mul hX j p).add (hf.scale b) hX using 1
  funext y
  ring

end Transport
end FengWangKac.Boltzmann
