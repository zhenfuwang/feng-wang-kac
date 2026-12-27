import FengWangKac.BoltzmannHighFrequency
import FengWangKac.BoltzmannLogPositive

/-! # Charging the pair logarithm to the high and intermediate moments -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B : ℝ → ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {X Y : ℝ → State n} {C' a' : ℝ}
variable {p : Pair} {z : Event}

def hardWindow (γ R : ℝ) (v : Velocity) := hardTail γ R (‖v‖^2)
def logCharge (c C A : ℝ) (p : Pair) := logAmplitude c C + A * energy p
def highFactor (b : Angular) (c C A : ℝ) := 4 * b.mass * (logAmplitude c C + 2*A)

theorem hardWindow_nonneg (γ R : ℝ) (v : Velocity) : 0 ≤ hardWindow γ R v :=
  hardTail_nonneg γ R (sq_nonneg _)

theorem highFactor_nonneg (hb : b.Cutoff) (c C : ℝ) (hA : 0 ≤ A) :
    0 ≤ highFactor b c C A := by
  have hm := hb.mass_pos
  unfold highFactor logAmplitude
  positivity

theorem peak_tail (γ R : ℝ) (p : Pair) :
    hardTail γ R (peak p) ≤ pairSum (hardWindow γ R) p := by
  unfold peak pairSum
  rcases le_total (‖p.2‖^2) (‖p.1‖^2) with hy|hy
  · rw [max_eq_left hy]
    exact le_add_of_nonneg_right (hardWindow_nonneg γ R p.2)
  rw [max_eq_right hy]
  exact le_add_of_nonneg_left (hardWindow_nonneg γ R p.1)

theorem peak_cost (hγ : 0 < γ) (hγ' : γ ≤ 1) (hR : 1 ≤ R) (he : 2*R^2 < energy p) :
    peak p * peak p ^ (γ/2) ≤ 2 *
      (pairSum (hardWindow γ R) p + R^γ * pairSum (energyWindow R) p) := by
  have hp := (peak_bounds p).1
  have ht := peak_tail γ R p
  have hw : 0 ≤ pairSum (energyWindow R) p := add_nonneg (window_nonneg _ _) (window_nonneg _ _)
  by_cases hx : 2*R^2 ≤ peak p
  · rw [hardTail,if_pos hx,Real.rpow_add (by nlinarith : 0 < peak p),Real.rpow_one] at ht
    linarith only [ht,mul_nonneg hp (Real.rpow_nonneg hp (γ/2)),
      mul_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ R) γ) hw]
  have hb : peak p ≤ pairSum (energyWindow R) p := peak_window he
  have hm := mul_le_mul hb (middle_power hγ hγ' hR hp (le_of_not_ge hx))
    (Real.rpow_nonneg hp _) hw
  linarith only [hm,ht,hardTail_nonneg γ R hp]

theorem high_cost (hb : b.Cutoff) (hγ : 0 < γ) (hγ' : γ ≤ 1) (hR : 1 ≤ R)
    (hA : 0 ≤ A) (c C D : ℝ) (p : Pair) :
    (highRate b γ D R).pair.frequency p * logCharge c C A p ≤ highFactor b c C A *
      (pairSum (hardWindow γ R) p + R^γ * pairSum (energyWindow R) p) := by
  have hm := hb.mass_pos.le
  have ht := abs_nonneg (log (C^2) - log (c^2))
  have hl : 0 ≤ logCharge c C A p := add_nonneg ht (mul_nonneg hA (energy_nonneg p))
  by_cases he : energy p ≤ 2*R^2
  · rw [high_zero b γ D he,zero_mul]
    exact mul_nonneg (highFactor_nonneg hb c C hA)
      (add_nonneg (add_nonneg (hardWindow_nonneg _ _ _) (hardWindow_nonneg _ _ _))
        (mul_nonneg (by positivity) (add_nonneg (window_nonneg _ _) (window_nonneg _ _))))
  have hp : 1 ≤ peak p := by nlinarith [(peak_bounds p).2]
  have hs : logCharge c C A p ≤ (logAmplitude c C + 2*A) * peak p := by
    rw [logCharge,add_mul,mul_assoc,mul_left_comm 2]
    exact add_le_add (le_mul_of_one_le_right ht hp)
      (mul_le_mul_of_nonneg_left (peak_bounds p).2 hA)
  have hf := (high_le hb hγ D R p).trans (mul_le_mul_of_nonneg_right (peak_power hγ hγ' p) hm)
  refine (mul_le_mul hf hs hl (by positivity)).trans ?_
  have hu : 0 ≤ 2 * b.mass * (logAmplitude c C + 2*A) := by unfold logAmplitude; positivity
  have h := mul_le_mul_of_nonneg_left (peak_cost hγ hγ' hR (lt_of_not_ge he)) hu
  unfold highFactor
  linarith only [h]

end FengWangKac.Boltzmann
