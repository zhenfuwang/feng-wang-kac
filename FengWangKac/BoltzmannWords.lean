import FengWangKac.BoltzmannRecoilMoment
import FengWangKac.HigherBernsteinBasic
import FengWangKac.HigherNorm
import FengWangKac.BoltzmannTaylor

/-! # Finite sets of ordered derivatives and coordinate bounds -/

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

def wordsThrough : ℕ → Finset Word
  | 0 => {[]}
  | n+1 => insert [] (Finset.univ.biUnion fun i : Fin 3 =>
      (wordsThrough n).image (List.cons i))

@[simp] theorem mem_wordsThrough : I ∈ wordsThrough n ↔ I.length ≤ n := by
  induction n generalizing I with
  | zero => simp [wordsThrough]
  | succ n ih =>
    cases I with
    | nil => simp [wordsThrough]
    | cons i I => simp [wordsThrough,ih]

theorem word_contDiff (hf : ContDiff ℝ n f) (hi : I.length + k ≤ n) :
    ContDiff ℝ k (partialD I f) := by
  induction I generalizing k with
  | nil =>
    apply hf.of_le
    exact Nat.cast_le.mpr (by simpa using hi)
  | cons i I ih =>
    have h := ih (k := k+1) (by simp only [List.length_cons] at hi; omega)
    rw [Nat.cast_add,Nat.cast_one] at h
    exact (h.fderiv_right (m := k) le_rfl).clm_apply contDiff_const

theorem word_continuous (hf : ContDiff ℝ n f) (hi : I.length ≤ n) :
    Continuous (partialD I f) :=
  (word_contDiff (I := I) (k := 0) hf (by omega)).continuous

theorem word_differentiable (hf : ContDiff ℝ n f) (hi : I.length < n) :
    Differentiable ℝ (partialD I f) :=
  (word_contDiff (I := I) (k := 1) hf hi).differentiable (by simp)

theorem basis_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Velocity →L[ℝ] E) (h : ∀ i, ‖T (basis i)‖ ≤ C) : ‖T‖ ≤ 3*C := by
  have hC := (norm_nonneg _).trans (h 0)
  refine T.opNorm_le_bound (by positivity) fun y => ?_
  have he : (∑ i, ⟪y,basis i⟫_ℝ • basis i) = y := by
    simpa only [basis,EuclideanSpace.basisFun_apply,real_inner_comm _ y] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr' y
  have hy := congrArg T he
  simp only [map_sum,map_smul] at hy
  rw [← hy]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => ‖y‖*C)
    (fun i _ => ?_)).trans_eq ?_)
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (by simpa [norm_basis] using abs_real_inner_le_norm y (basis i))
      (h i) (norm_nonneg _) (norm_nonneg _)
  · simp
    ring

theorem first_basis_bound (h : ∀ i, |D (basis i) f v| ≤ C) :
    ‖fderiv ℝ f v‖ ≤ 3*C :=
  basis_bound _ (fun i => (Real.norm_eq_abs _).trans_le (h i))

theorem second_basis_bound (hf : ContDiff ℝ 2 f)
    (h : ∀ i j, |D (basis i) (D (basis j) f) v| ≤ C) :
    ‖fderiv ℝ (fderiv ℝ f) v‖ ≤ 3*(3*C) := by
  refine basis_bound _ fun i => basis_bound _ fun j => ?_
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl v
  have he : D (basis i) (D (basis j) f) v =
      fderiv ℝ (fderiv ℝ f) v (basis i) (basis j) := by
    unfold D
    rw [(hd.hasFDerivAt.clm_apply (hasFDerivAt_const (basis j) v)).fderiv]
    simp
  rw [Real.norm_eq_abs,← he]
  exact h i j

end FengWangKac.Boltzmann
