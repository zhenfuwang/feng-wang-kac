import FengWangKac.BoltzmannHSLxmPerturb

/-! # Positive linear combinations of projected observables -/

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

def sumTest (c y : Fin k → ℝ) := ∑ i, c i * y i

theorem sumTest_contDiff (c : Fin k → ℝ) : ContDiff ℝ 1 (sumTest c) := by
  unfold sumTest
  fun_prop

theorem sumTest_perturb (c y : Fin k → ℝ) (j : Fin k) (t : ℝ) :
    sumTest (fun i => c i + if i = j then t else 0) y = sumTest c y + t*y j := by
  simp [sumTest, add_mul,Finset.sum_add_distrib,ite_mul]

structure Cloud.Stable (X : Cloud A Ω T C) (F : (Fin k → ℝ) → ℝ) : Prop where
  regular : ContDiff ℝ 1 F
  weighted : ∀ c : Fin k → ℝ, (∀ i, 0 ≤ c i) → ∀ n : ℕ,
    X.Good (fun y => F y * (sumTest c y)^n)

theorem Cloud.Stable.good (h : X.Stable F) : X.Good F := by
  simpa using h.weighted (fun _ => 0) (fun _ => le_rfl) 0

theorem Cloud.Stable.scale (h : X.Stable F) (a : ℝ) : X.Stable (fun y => a*F y) := by
  refine ⟨contDiff_const.mul h.regular,fun c hc n => ?_⟩
  simpa only [mul_assoc] using (h.weighted c hc n).scale a

theorem Cloud.Stable.add (hf : X.Stable F) (hg : X.Stable G) (hX : X.Bounded R D) :
    X.Stable (fun y => F y + G y) := by
  refine ⟨hf.regular.add hg.regular,fun c hc n => ?_⟩
  simpa only [add_mul] using (hf.weighted c hc n).add (hg.weighted c hc n) hX

end Transport
end FengWangKac.Boltzmann
