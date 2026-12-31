import FengWangKac.BoltzmannContinuationMoments

/-! # Truncated exponential weights

For `P` the exponential series through degree `N`, the derivative is
`P(x) - x^N/N!`. Its logarithmic derivative is nonincreasing on the
positive axis. We use this to bound outgoing weights without imposing
any Gaussian exponent on a stopped solution.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Exponential
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ}

/-- The individual terms of the exponential series. -/
def term (k : ℕ) (x : ℝ) := x^k / k.factorial

/-- Truncation at degree `N`, including the constant term. -/
def poly (N : ℕ) (x : ℝ) := ∑ k ∈ Finset.range (N+1), term k x

theorem term_nonneg (hx : 0 ≤ x) (k : ℕ) : 0 ≤ term k x := by unfold term; positivity

theorem term_mul (k : ℕ) (x y : ℝ) : term k (x*y) = term k x * y^k := by
  rw [term,term,mul_pow]
  ring

theorem term_derivative (k : ℕ) (x : ℝ) : HasDerivAt (term (k+1)) (term k x) x := by
  have hd := (hasDerivAt_pow (k+1) x).div_const (((k+1).factorial:ℕ):ℝ)
  rw [Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul,mul_div_mul_left _
    _ (by positivity : ((k+1:ℕ):ℝ) ≠ 0)] at hd
  unfold term
  rw [Nat.factorial_succ,Nat.cast_mul]
  exact hd

theorem term_curvature (k : ℕ) (x : ℝ) :
    term (k+2) x * curvature k = x^2 * term k x := by
  unfold term curvature
  rw [pow_add,Nat.factorial_succ,Nat.factorial_succ]
  push_cast
  field_simp
  ring

theorem poly_zero (x : ℝ) : poly 0 x = 1 := by simp [poly,term]

theorem poly_at_zero (N : ℕ) : poly N 0 = 1 := by
  simp [poly,Finset.sum_range_succ',term]

theorem poly_succ (N : ℕ) (x : ℝ) : poly (N+1) x = poly N x + term (N+1) x :=
  Finset.sum_range_succ _ _

theorem poly_mono (hx : 0 ≤ x) : Monotone (fun n => poly n x) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [poly_succ]
  exact le_add_of_nonneg_right (term_nonneg hx _)

theorem poly_pos (hx : 0 ≤ x) (N : ℕ) : 0 < poly N x :=
  (show 0 < poly 0 x by rw [poly_zero]; norm_num).trans_le (poly_mono hx (Nat.zero_le N))

theorem poly_le (hx : 0 ≤ x) (N : ℕ) : poly N x ≤ exp x :=
  Real.sum_le_exp_of_nonneg hx _

theorem poly_limit (x : ℝ) : Tendsto (fun N => poly N x) atTop (𝓝 (exp x)) := by
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp ℝ x).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

theorem poly_derivative (N : ℕ) (x : ℝ) :
    HasDerivAt (poly N) (poly N x - term N x) x := by
  induction N with
  | zero =>
    simp only [show poly 0 = fun _ => 1 from funext poly_zero,term,pow_zero,
      Nat.factorial_zero,Nat.cast_one,div_one,sub_self]
    exact hasDerivAt_const x _
  | succ N ih =>
    rw [show poly (N+1) = fun y => poly N y + term (N+1) y from funext (poly_succ N),
      add_sub_cancel_right]
    simpa using ih.add (term_derivative N x)

theorem poly_continuous (N : ℕ) : Continuous (poly N) :=
  continuous_iff_continuousAt.mpr fun x => (poly_derivative N x).continuousAt

end FengWangKac.Boltzmann.Continuation.Exponential
