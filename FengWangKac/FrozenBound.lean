import FengWangKac.FluxTailPair
import FengWangKac.EntropyBalance

/-!
# A time-integrable bound for logarithmic generator tests

After integration by parts the generator pairs the absolute particle
score with the flux at the frozen test time. Young's inequality bounds
this pairing by the absolute dissipation and a constant on the energy
sublevel, uniformly in the test time.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace

namespace FengWangKac

variable {N : ℕ} {G H K : ℝ} {f : Velocity → ℝ}

/-- The mixed collision term with the normalization of the generator. -/
def frozenPairing (f : Velocity → ℝ) (V p : Configuration N) :=
  (∑ i, ∑ j ∈ Ioi i, ⟪p i - p j, collisionFlux f (V i) (V j)⟫_ℝ) / N

private theorem coulomb_abs_young (z p q : Velocity) :
    |⟪p, coulomb z q⟫_ℝ| ≤ ⟪p, coulomb z p⟫_ℝ + ⟪coulomb z q, q⟫_ℝ := by
  have h := coulomb_young zero_lt_one z p q
  have h' := coulomb_young zero_lt_one z (-p) q
  have he : coulomb z (-p) = -coulomb z p := by
    simp only [coulomb, inner_neg_right, neg_div, neg_smul]
    module
  have hn : 0 ≤ ⟪coulomb z q, q⟫_ℝ := by rw [real_inner_comm]; exact coulomb_nonneg _ _
  rw [he, inner_neg_left, inner_neg_left, inner_neg_right] at h'
  rw [abs_le]
  constructor <;> linarith

def frozenConstant (N : ℕ) (K G H : ℝ) : ℝ :=
  (∑ i : Fin N, ∑ _ ∈ Ioi i, 4 * G * (3 * G + 5 * H) * ((K * N) * (K * N))) / N

theorem FluxBounds.frozenPairing_le (h : FluxBounds f G H) {V : Configuration N}
    (hs : V ∈ lowEnergy K N) (p : Configuration N) :
    |frozenPairing f V p| ≤ collisionForm V p + frozenConstant N K G H := by
  have hu (i : Fin N) : bracket (V i) ^ 2 ≤ K * N :=
    (single_le_sum (f := fun k => bracket (V k) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans hs
  have hg := h.gradient_nonneg
  have hh := h.hessian_nonneg
  simp only [frozenPairing, frozenConstant, collisionForm, abs_div, Nat.abs_cast, ← add_div,
    filter_lt_eq_Ioi, ← sum_add_distrib]
  refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans ?_) (Nat.cast_nonneg _)
  refine sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro j _
  refine (coulomb_abs_young (V i - V j) (p i - p j)
    (logGradient f (V i) - logGradient f (V j))).trans (add_le_add le_rfl ?_)
  refine (le_abs_self _).trans ((h.pair_energy_le (V i) (V j)).trans ?_)
  refine (div_le_self (by positivity) ((bracket_ge_one _).trans
    (le_add_of_nonneg_right (bracket_pos _).le))).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hu i) (hu j) (sq_nonneg _)
    ((sq_nonneg _).trans (hu i))) (by positivity)

end FengWangKac
