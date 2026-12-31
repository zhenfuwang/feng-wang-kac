import FengWangKac.BoltzmannFifthHardy

/-! # Normalized energy weights independent of the distinguished particle -/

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

def omitLabel (i : Fin n) (V : Configuration n) := Function.update V i 0
def share (i j : Fin n) (V : Configuration n) :=
  bracket (omitLabel i V j) ^ 2 / FengWangKac.energy (omitLabel i V)

theorem energy_positive (i : Fin n) (V : Configuration n) : 0 < FengWangKac.energy V :=
  (Nat.cast_pos.mpr (Fin.pos i)).trans_le (energy_ge_count _)

theorem omit_smooth (i : Fin n) : ContDiff ℝ 1 (omitLabel i) := by
  refine contDiff_pi.mpr fun j => ?_
  by_cases hj : j = i
  · subst j
    simp only [omitLabel,Function.update_self]
    exact contDiff_const
  simp only [omitLabel,Function.update_of_ne hj]
  exact contDiff_apply ℝ Velocity j

theorem omit_le (i : Fin n) (V : Configuration n) :
    FengWangKac.energy (omitLabel i V) ≤ FengWangKac.energy V := by
  have hh := energy_update V i (V i)
  rw [Function.update_eq_self] at hh
  rw [omitLabel,energy_update,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero]
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) hh.ge

theorem share_passive (i j : Fin n) : Passive i (share i j) := by
  constructor
  · have hd : ContDiff ℝ 1 (fun V => bracket (omitLabel i V j)^2) := by
      simp only [bracket_sq]
      exact contDiff_const.add (((contDiff_apply ℝ Velocity j).comp (omit_smooth i)).norm_sq ℝ)
    exact hd.div ((contDiff_energy.of_le (by simp)).comp (omit_smooth i))
      (fun _ => (energy_positive i _).ne')
  · intro V
    have hp := energy_positive i (omitLabel i V)
    exact ⟨div_nonneg (sq_nonneg _) hp.le,div_le_one_of_le₀
      (Finset.single_le_sum (f := fun k => bracket (omitLabel i V k)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)) hp.le⟩
  intro V v
  simp only [share,omitLabel,Function.update_idem]

theorem share_total (i : Fin n) (V : Configuration n) : (∑ j, share i j V) = 1 := by
  rw [show (∑ j, share i j V) = FengWangKac.energy (omitLabel i V) /
    FengWangKac.energy (omitLabel i V) by simp only [share,← Finset.sum_div];rfl]
  exact div_self (energy_positive i _).ne'

theorem share_bound (hij : i ≠ j) (V : Configuration n) :
    bracket (V j)^2 / FengWangKac.energy V ≤ share i j V := by
  have hx : omitLabel i V j = V j := Function.update_of_ne hij.symm _ _
  rw [share,hx]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (energy_positive i _) (omit_le i V)

end Late
end FengWangKac.Boltzmann
