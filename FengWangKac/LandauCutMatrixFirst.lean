import FengWangKac.LandauCutJetInequality
import FengWangKac.LandauCutFirst
import FengWangKac.HigherCutoffProfile

/-! # Keeping one cutoff factor in the first derivative of the diffusion matrix -/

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

theorem first_product (hα : α ∈ Icc (0:ℝ) 1) (hβ : 0 < α → r*|β| ≤ M)
    (hr : 0 < r) (hA : r*|A| ≤ C) (hB : r^2*|B| ≤ C) :
    r^2 * |(β*α + α*β)*A + α^2*B| ≤ (2*M*C+C)*α := by
  rcases hα.1.eq_or_lt with h|h
  · rw [← h]
    simp
  have hu := mul_le_mul (hβ h) hA (by positivity) ((by positivity : 0 ≤ r*|β|).trans (hβ h))
  rw [show (β*α + α*β)*A = (2*α)*(β*A) by ring]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg _)).trans ?_
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2*α),abs_mul,abs_mul,abs_of_nonneg (sq_nonneg α)]
  calc
    _ = 2*α*((r*|β|)*(r*|A|)) + α^2*(r^2*|B|) := by ring
    _ ≤ 2*α*(M*C) + α*C := add_le_add (mul_le_mul_of_nonneg_left hu (by positivity))
      (mul_le_mul (pow_le_of_le_one h.le hα.2 (by decide)) hB (by positivity) h.le)
    _ = _ := by ring

theorem first_matrix (hc : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ ⦃ε R B f⦄, 0 < ε → 1 ≤ R → Data (2*R) B f → First ε f C →
      ∀ x i j k, bracket x^2 * |D (basis k) (matrix ε R f i j) x| ≤ K*bernsteinCutoff R x := by
  obtain ⟨M,hm,hM⟩ := Cutoff.radial
  have hm' := zero_lt_one.trans_le hm
  refine ⟨2*M*C+C,by positivity,?_⟩
  intro ε R B f he hr hf ha x i j k
  have hR := zero_lt_one.trans_le hr
  have hd := (bernsteinCutoff_smooth R).differentiable (by simp)
  have hg := (entry_smooth he (by positivity) hf.support hf.smooth.continuous i j).differentiable
    (by simp)
  rw [show matrix ε R f i j = fun y => (bernsteinCutoff R y * bernsteinCutoff R y) *
    entry ε f i j y by funext y; simp only [matrix,sq],D_mul (hd.fun_mul hd) hg,D_mul hd hd,
    ← sq]
  refine first_product (bernsteinCutoff_range R x) ?_ (bracket_pos x) (ha i j x).1
    ((ha i j x).2 k)
  intro h
  have hh := (hM R hr).gradient hm x h (basis k)
  have hz : weightedCutoff 0 (bernsteinCutoff R) = bernsteinCutoff R := by
    funext y; simp [weightedCutoff]
  simpa only [Cutoff.first,hz,Nat.mul_zero,pow_zero,one_mul,gradient_inner,abs_mul,
    abs_of_pos (bracket_pos x),norm_basis,mul_one] using hh

end Cut

end Landau

end FengWangKac
