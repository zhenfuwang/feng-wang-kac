import FengWangKac.BoltzmannFifthCollect

/-! # A drift estimate for the fifth moment divided by the empirical second moment -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Late
open JointEntropyPair Sharp Sums InformationTheory LongTime Relaxation Appendix

variable {n k m : ℕ} {i j : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {p : Pair} {σ : Direction} {V : Configuration n} {F G : Configuration n → ℝ}
variable {x y z h X Y S I : ℝ} {Z : ∀ n, ℝ → State n}
variable {μ : Measure Velocity} {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ}
variable {ξ η : Velocity} {ρ κ : ℝ} {ι : Type*}
open ParticleFI ParticleFI.Marginal
variable {P : Configuration n → Configuration n} {χ : Configuration n → ℝ}
variable {U H : Configuration n → Velocity}
variable {J : ℝ}

def high (γ : ℝ) (V : Configuration n) := ∑ i, bracket (V i) ^ (5+γ)
def kept (γ : ℝ) (V : Configuration n) := portion V * high γ V
def totalCost (γ : ℝ) (V : Configuration n) :=
  pairs (fun i j => cost γ (extract i j V))

theorem high_nn (γ : ℝ) (V : Configuration n) : 0 ≤ high γ V :=
  Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (bracket_pos _).le _)

theorem kept_nn (γ : ℝ) (V : Configuration n) : 0 ≤ kept γ V :=
  mul_nonneg (portion_range V).1 (high_nn γ V)

theorem bound_pair (γ : ℝ) (hij : i ≠ j) (V : Configuration n) :
    portion V * cost γ (extract i j V) ≤
      (32*n)*charge V i j - (portion V/64)*(bracket (V i)^(5+γ)+bracket (V j)^(5+γ)) := by
  have hh := mul_le_mul_of_nonneg_left (charge_bound hij V)
    (by positivity : (0:ℝ) ≤ 32*n)
  rw [cost,price,portion]
  simp only [extract] at hh ⊢
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]

theorem bound_sum (γ : ℝ) (V : Configuration n) :
    portion V * totalCost γ V ≤
     32*n*(FengWangKac.energy V + 2*totalSingular V) - ((n:ℝ)-1)/64 * kept γ V := by
  rw [totalCost,pairs_mul]
  refine (pairs_mono (fun i j h => bound_pair γ h.ne V)).trans ?_
  rw [Sums.pairs_sub,← pairs_mul,← pairs_mul,pair_projection]
  refine (sub_le_sub (mul_le_mul_of_nonneg_left (charge_sum V)
    (by positivity : (0:ℝ) ≤ 32*n)) le_rfl).trans_eq ?_
  rw [kept,high]
  ring

def error (V : Configuration n) := 64*(FengWangKac.energy V + 2*totalSingular V)

theorem error_nonneg (V : Configuration n) : 0 ≤ error V := by
  have hh := total_nonneg V
  have he := (Nat.cast_nonneg (α := ℝ) n).trans (energy_ge_count V)
  unfold error
  positivity

theorem normalized (hn : 2 ≤ n) (γ : ℝ) (V : Configuration n) :
    ((n:ℝ)-1)⁻¹ * (portion V * totalCost γ V) ≤ error V - kept γ V/64 := by
  have ht : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ)-1 := by linarith
  rw [inv_mul_le_iff₀ hp]
  have hh := mul_nonneg (show 0 ≤ (n:ℝ)-2 by linarith) (error_nonneg V)
  unfold error at hh ⊢
  linarith only [bound_sum γ V,hh]

end Late
end FengWangKac.Boltzmann
