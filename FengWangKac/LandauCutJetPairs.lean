import FengWangKac.LandauCutJetSize

/-! # Paying for the first coefficient derivative with the elliptic energy -/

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

structure Coefficients (n : ℕ) (C α : ℝ) (H : Entries) (ψ : Velocity → ℝ) (x : Velocity) : Prop where
  first : ∀ i j k, bracket x^2 * |D (basis k) (H i j) x| ≤ C*α
  higher : ∀ i j, ∀ I : Word, I.length ≤ n → |partialD I (H i j) x| ≤ C
  source : ∀ I : Word, I.length ≤ n → |partialD I ψ x| ≤ C

variable {H : Entries}

theorem Coefficients.pair (ha : Coefficients n C α H ψ x) (hc : 0 < c) (hm : 0 < M)
    (hC : 0 < C) (hα : 0 ≤ α) (hs : Coercive c x S) (hp : Prior n m₀ M f x)
    (i j : Fin 3) {p : Split} (hi : I.length = n) (hh : p ∈ splits I) :
    |Ordered.pair (H i j) (partialD [i,j] f) p x| ≤
      C*(M+1+(√c)⁻¹)*jetSize n m₀ α S f x := by
  obtain ⟨hl,he⟩ := split_lengths hh
  have hz := jetSize_pos n m₀ hα S f x
  have hw := weight_pos m₀ x
  rw [Ordered.pair,abs_mul,← Ordered.derivative_append]
  by_cases h : p.1.length = 1
  · have hd : bracket x^2 * |partialD p.1 (H i j) x| ≤ C*α := by
      obtain ⟨k,hk⟩ := List.length_eq_one_iff.mp h
      rw [hk]
      exact ha.first i j k
    have hv := hs.control hc f (show (p.2 ++ [i,j]).length = n+1 by simp; omega)
    calc
      _ ≤ |partialD p.1 (H i j) x| * (bracket x^2 * (√c)⁻¹ * √(energy n S f x)) :=
        mul_le_mul_of_nonneg_left hv (abs_nonneg _)
      _ = bracket x^2 * |partialD p.1 (H i j) x| * ((√c)⁻¹ * √(energy n S f x)) := by ring
      _ ≤ C*α * ((√c)⁻¹ * √(energy n S f x)) := mul_le_mul_of_nonneg_right hd (by positivity)
      _ = C*(√c)⁻¹ * (α * √(energy n S f x)) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hC.le)
        (le_add_of_nonneg_left (by positivity)) (by positivity) (by positivity)
  · refine (mul_le_mul (ha.higher i j _ (by omega))
      (hp.word hm hα S (by simp; omega)) (abs_nonneg _) hC.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hC.le) hz.le

end Cut

end Landau

end FengWangKac
