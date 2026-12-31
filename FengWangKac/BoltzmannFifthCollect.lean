import FengWangKac.BoltzmannFifthWeighted

/-! # Summing the two-velocity errors against the normalized total energy -/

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

open Finset

def portion (V : Configuration n) := (n:ℝ) / FengWangKac.energy V
def charge (V : Configuration n) (i j : Fin n) :=
  bracket (V i)^2 * bracket (V j)^2 / FengWangKac.energy V +
    (singularShare i j V + singularShare j i V)

theorem portion_range (V : Configuration n) : portion V ∈ Set.Icc (0:ℝ) 1 := by
  have hp := (Nat.cast_nonneg (α := ℝ) n).trans (energy_ge_count V)
  exact ⟨div_nonneg (Nat.cast_nonneg _) hp,div_le_one_of_le₀ (energy_ge_count V) hp⟩

theorem charge_nn (V : Configuration n) (i j : Fin n) : 0 ≤ charge V i j :=
  add_nonneg (div_nonneg (by positivity) (energy_positive i V).le)
    (add_nonneg (singular_nonneg _ _ _) (singular_nonneg _ _ _))

theorem charge_sum (V : Configuration n) :
    pairs (charge V) ≤ FengWangKac.energy V + 2*totalSingular V := by
  have ha : pairs (charge V) ≤ ∑ i, ∑ j, charge V i j := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    split
    · exact le_rfl
    exact charge_nn V i j
  refine ha.trans_eq ?_
  have hb : (∑ i, ∑ j, bracket (V i)^2 * bracket (V j)^2 / FengWangKac.energy V) =
      FengWangKac.energy V := by
    simp only [← sum_div,← mul_sum,← sum_mul]
    change FengWangKac.energy V * FengWangKac.energy V / FengWangKac.energy V = _
    exact mul_self_div_self _
  simp only [charge,sum_add_distrib,hb]
  have hc : (∑ i, ∑ j, singularShare j i V) = totalSingular V := sum_comm
  rw [hc,two_mul]
  rfl

theorem charge_bound (hij : i ≠ j) (V : Configuration n) :
    (bracket (V i)^2 * bracket (V j)^2 +
      (bracket (V i)^2+bracket (V j)^2)*(speed (extract i j V)^2)⁻¹) /
        FengWangKac.energy V ≤ charge V i j := by
  rw [charge,add_div]
  refine add_le_add le_rfl ?_
  let q := (‖V i - V j‖^2)⁻¹
  have hn : 0 ≤ q := by unfold q; positivity
  have hi := mul_le_mul_of_nonneg_right (share_bound hij V) hn
  have hj := mul_le_mul_of_nonneg_right (share_bound hij.symm V) hn
  rw [singularShare,singularShare,norm_sub_rev (V j) (V i)]
  change (bracket (V i)^2+bracket (V j)^2)*q / _ ≤ _
  rw [mul_div_right_comm,add_div,add_mul,add_comm]
  exact add_le_add hi hj

end Late
end FengWangKac.Boltzmann
