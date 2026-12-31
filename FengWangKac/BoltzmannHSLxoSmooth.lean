import FengWangKac.BoltzmannHSLxoWeight

/-! # Mixed products of arbitrary smooth one-dimensional functions -/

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


theorem Cloud.Stable.multiplier (hf : X.Stable F) (hX : X.Bounded R D)
    (j : Fin k) (hψ : ContDiff ℝ 1 ψ) : X.Stable (fun y => F y * ψ (y j)) := by
  have hs := hf.regular.mul (hψ.comp (contDiff_apply ℝ ℝ j))
  refine ⟨hs,fun c hc n => ?_⟩
  have hd := hs.mul ((sumTest_contDiff c).pow n)
  refine hX.closed hd fun ε hε => ?_
  have hw := hf.weighted c hc n
  obtain ⟨p,hp⟩ := weighted_approx hw.regular j hψ hX.radius hε
  have hr := (hf.primitive_add_mul hX j p (ψ 0)).weighted c hc n
  refine ⟨_,hr,?_⟩
  have h₁ : (fun y => F y * (sumTest c y)^n * ψ (y j)) =
      (fun y => F y * ψ (y j) * (sumTest c y)^n) := funext (fun _ => mul_right_comm _ _ _)
  have h₂ : (fun y => F y * (sumTest c y)^n *
      (Comparison.primitive (fun t => p.eval t) (y j) + ψ 0)) =
      (fun y => F y * (Comparison.primitive (fun t => p.eval t) (y j) + ψ 0)
        * (sumTest c y)^n) := funext (fun _ => mul_right_comm _ _ _)
  rw [← h₁,← h₂]
  intro x hx
  obtain ⟨hl,hd⟩ := hp x hx
  exact ⟨by simpa only [mul_right_comm (F x) ((sumTest c x)^n)] using hl,hd⟩

theorem Cloud.Stable.product (h : X.Stable (fun _ => 1)) (hX : X.Bounded R D)
    (φ : Fin k → ℝ → ℝ) (hφ : ∀ j, ContDiff ℝ 1 (φ j)) :
    X.Stable (fun y => ∏ i, φ i (y i)) := by
  have hh (s : Finset (Fin k)) : X.Stable (fun y => ∏ i ∈ s, φ i (y i)) := by
    induction s using Finset.induction_on with
    | empty => simpa using h
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      simpa only [mul_comm] using ih.multiplier hX i (hφ i)
  exact hh _

end Transport
end FengWangKac.Boltzmann
