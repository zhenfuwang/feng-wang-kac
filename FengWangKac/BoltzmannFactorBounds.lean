import FengWangKac.BoltzmannHermite

/-! # A common Gaussian majorant for the factors in the differentiated equation -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Boltzmann

variable {b : Angular} {ε γ ν θ s t r c a L C T R m M : ℝ}
variable {σ τ ω e d : Direction} {v w y z : Velocity} {p : Pair}
variable {f g h : Velocity → ℝ} {β : ℝ → ℝ}

open Sums Higher HigherBernstein Bernstein
open scoped ContDiff

variable {P A B : Velocity → ℝ} {I J K : Word} {i j : Fin 3}
variable {n k : ℕ} {x : Spin} {L₀ K₀ Λ : ℝ}

structure FactorBounds (P : Velocity → ℝ) (a Λ : ℝ) : Prop where
  temperature : 0 < a
  one : 1 ≤ Λ
  smooth : ContDiff ℝ 2 P
  value : ∀ y z, ‖y-z‖ ≤ 1 → |P z| ≤ Λ * veil a y
  first : ∀ y z, ‖y-z‖ ≤ 1 → ‖fderiv ℝ P z‖ ≤ Λ * veil a y
  second : ∀ y z, ‖y-z‖ ≤ 1 → ‖fderiv ℝ (fderiv ℝ P) z‖ ≤ Λ * veil a y
  square : ∀ y, P y ^ 2 ≤ Λ * veil a y * thermal a 0 y

def MaxwellBounds (a Λ : ℝ) : Prop :=
  ∀ I : Word, I.length ≤ 3 → FactorBounds (partialD I (thermal a 0)) a Λ

theorem MaxwellBounds.base (h : MaxwellBounds a Λ) : FactorBounds (thermal a 0) a Λ :=
  h [] (by simp)

theorem maxwell_bounds (ha : 0 < a) : ∃ Λ, MaxwellBounds a Λ := by
  choose C hC h₁ using fun I => ((thermal_hermite a).word I).decay ha
  choose B hB h₂ using fun I => ((thermal_hermite a).word I).square_decay ha
  let K := 1 + ∑ I ∈ wordsThrough 5, (C I + B I)
  have hp (I) : 0 ≤ C I + B I := add_nonneg (hC I) (hB I)
  have hk : 1 ≤ K := le_add_of_nonneg_right (Finset.sum_nonneg fun I _ => hp I)
  have hb (I : Word) (hi : I.length ≤ 5) : C I + B I ≤ K :=
    (Finset.single_le_sum (f := fun I => C I + B I) (fun I _ => hp I)
      (mem_wordsThrough.mpr hi)).trans (le_add_of_nonneg_left zero_le_one)
  have hv (I : Word) (hi : I.length ≤ 5) (y z : Velocity) (hy : ‖y-z‖ ≤ 1) :
      |partialD I (thermal a 0) z| ≤ K * veil a y :=
    (h₁ I y z hy).trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right (hB I)).trans (hb I hi)) (veil_pos _ _).le)
  refine ⟨9*K,fun I hi => ?_⟩
  have hd : ContDiff ℝ 2 (partialD I (thermal a 0)) :=
    ((thermal_hermite a).word I).smooth.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  refine ⟨ha,by linarith,hd,?_,?_,?_,?_⟩
  · intro y z hy
    exact (hv I (by omega) y z hy).trans
      (mul_le_mul_of_nonneg_right (by linarith) (veil_pos _ _).le)
  · intro y z hy
    refine (first_basis_bound (C := K*veil a y) ?_).trans ?_
    · exact fun i => hv (i::I) (by simp; omega) y z hy
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (veil_pos _ _).le
  · intro y z hy
    refine (second_basis_bound hd (C := K*veil a y) ?_).trans_eq (by ring)
    exact fun i j => hv (i::j::I) (by simp; omega) y z hy
  · intro y
    refine (h₂ I y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (veil_pos _ _).le) ((thermal_density ha 0).pos _).le)
    linarith [hb I (by omega),hC I]

namespace FactorBounds

theorem pos (h : FactorBounds P a Λ) : 0 < Λ := zero_lt_one.trans_le h.one

theorem bound (h : FactorBounds P a Λ) (y : Velocity) : |P y| ≤ Λ * veil a y :=
  h.value y y (by simp)

theorem derivative (h : FactorBounds P a Λ) (y : Velocity) :
    ‖fderiv ℝ P y‖ ≤ Λ * veil a y := h.first y y (by simp)

theorem as_test (h : FactorBounds P a Λ) : TestBound P Λ := by
  refine ⟨h.pos.le,h.smooth,fun y => ?_,fun y => ?_,fun y => ?_⟩
  · rw [Real.norm_eq_abs]
    exact (h.bound y).trans (mul_le_of_le_one_right h.pos.le (veil_le h.temperature y))
  · exact (h.derivative y).trans (mul_le_of_le_one_right h.pos.le (veil_le h.temperature y))
  exact (h.second y y (by simp)).trans (mul_le_of_le_one_right h.pos.le (veil_le h.temperature y))

end FactorBounds

end FengWangKac.Boltzmann
