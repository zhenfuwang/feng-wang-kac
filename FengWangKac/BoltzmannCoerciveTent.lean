import FengWangKac.BoltzmannCoerciveSignals

/-! # A compact averaging kernel vanishing at zero relative speed -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HardRelaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x y z x' y' z' U B' N P Q Y₀ η δ₀ μ₀ ξ ρ θ₀ h₀ k₀ : ℝ}
variable {u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁ : ℝ} {e : Event} {h : Velocity → ℝ}
variable {zv : Velocity} {seq : ℕ → Velocity → ℝ}
open Metric
variable {U₀ : Orthogonal} {T₀ T₁ T₂ : Velocity → Velocity} {w' v' z'v : Velocity}
variable {κ : Velocity → ℝ} {φ : ℕ → ℕ} {μ' : Measure Pair}

def tent (z : Velocity) := max 0 ((1:ℝ)/2 - |‖z‖ - 1/2|)

theorem tent_cont : Continuous tent := by unfold tent; fun_prop

theorem tent_nonneg (z) : 0 ≤ tent z := le_max_left _ _

theorem tent_le (z) : tent z ≤ ‖z‖ :=
  max_le (norm_nonneg _) (by linarith only [neg_le_abs (‖z‖ - 1/2)])

theorem tent_zero {z : Velocity} (hz : 1 ≤ ‖z‖) : tent z = 0 :=
  max_eq_left (by linarith only [hz,le_abs_self (‖z‖ - 1/2)])

theorem tent_one (z) : tent z ≤ 1 := by
  rcases le_total 1 ‖z‖ with h|h
  · rw [tent_zero h]; norm_num
  exact (tent_le _).trans h

theorem tent_diff (v w : Velocity) : |tent v - tent w| ≤ ‖v-w‖ := by
  have h := (abs_abs_sub_abs_le_abs_sub (‖v‖-1/2) (‖w‖-1/2))
  rw [sub_sub_sub_cancel_right] at h
  obtain ⟨ha,hb⟩ := abs_le.mp (h.trans (abs_norm_sub_norm_le v w))
  unfold tent
  obtain h|h := le_total 0 (1/2 - |‖v‖ - 1/2|)
  all_goals
    obtain h'|h' := le_total 0 (1/2 - |‖w‖ - 1/2|)
    all_goals
      simp only [max_eq_left,max_eq_right,h,h',abs_le]
      constructor <;> linarith [norm_nonneg (v-w)]

theorem tent_int : Integrable tent :=
  tent_cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
      fun z hz => mem_closedBall.mpr (by
        rw [dist_zero_right]
        exact le_of_not_gt fun ht => hz (tent_zero ht.le)))

def mass := ∫ z, tent z

theorem mass_pos : 0 < mass := by
  apply integral_pos_of_integrable_nonneg_nonzero (x := (1/2:ℝ) • (pole : Velocity))
    tent_cont tent_int tent_nonneg
  norm_num [tent,norm_smul]

end HardRelaxation

end FengWangKac.Boltzmann
