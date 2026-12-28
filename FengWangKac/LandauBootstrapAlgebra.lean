import FengWangKac.LandauBootstrapRate

/-! # Products and finite contractions preserve the hierarchy of derivatives -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Bootstrap

open Cut
variable {U : Set ℝ} {F : ℝ → Velocity → ℝ}

theorem Tower.add (h : Tower m₀ U n u) (h' : Tower m₀ U n b) :
    Tower m₀ U n (fun t x => u t x + b t x) := by
  induction n generalizing u b with
  | zero => exact h.base.add h'.base
  | succ n ih =>
    obtain ⟨hu,v,hv,hv'⟩ := h
    obtain ⟨hb,w,hw,hw'⟩ := h'
    exact ⟨hu.add hb,fun t x => v t x + w t x,fun t ht x => (hv t ht x).add (hw t ht x),
      ih hv' hw'⟩

theorem Tower.smul (h : Tower m₀ U n u) (A : ℝ) : Tower m₀ U n (fun t x => A*u t x) := by
  induction n generalizing u with
  | zero => exact h.base.smul A
  | succ n ih =>
    obtain ⟨hu,v,hv,hv'⟩ := h
    exact ⟨hu.smul A,fun t x => A*v t x,fun t ht x => (hv t ht x).const_mul A,ih hv'⟩

theorem Tower.mul (h : Tower N U n u) (h' : Tower m₀ U n b) :
    Tower m₀ U n (fun t x => u t x * b t x) := by
  induction n generalizing u b with
  | zero => exact h.base.mul h'.base
  | succ n ih =>
    have h₁ := h.down
    have h₂ := h'.down
    obtain ⟨hu,v,hv,hv'⟩ := h
    obtain ⟨hb,w,hw,hw'⟩ := h'
    exact ⟨hu.mul hb,fun t x => v t x*b t x + u t x*w t x,
      fun t ht x => (hv t ht x).mul (hw t ht x),(ih hv' h₂).add (ih h₁ hw')⟩

theorem Tower.sum {b : Fin 3 → ℝ → Velocity → ℝ} (h : ∀ i, Tower m₀ U n (b i)) :
    Tower m₀ U n (fun t x => ∑ i, b i t x) := by
  simp only [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

end Bootstrap

end Landau

end FengWangKac
