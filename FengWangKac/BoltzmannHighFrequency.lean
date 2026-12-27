import FengWangKac.BoltzmannPovzner
import FengWangKac.BoltzmannHardFrequency

/-! # High-energy part of a finite hard-potential kernel -/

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

def highRate (b : Angular) (γ D R : ℝ) := ((full b γ).below D).above (2*R^2)

theorem hard_split (b : Angular) (γ : ℝ) (hd : 2*R^2 ≤ D) :
    Combination ((full b γ).below D) ((full b γ).below (2*R^2)) (highRate b γ D R) 1 1 := by
  intro z
  rw [highRate,Rate.above_eq,Rate.below_eq,Rate.below_eq]
  by_cases he : energy (before z) ≤ 2*R^2
  · simp [he,he.trans hd,not_lt.mpr he]
  simp [he,lt_of_not_ge he]

theorem high_bounded (hb : b.Cutoff) (hγ : 0 < γ) (D R : ℝ) :
    (highRate b γ D R).pair.Bounded (hardBound b γ D) :=
  Rate.bounded_of_le (hard_bounded hb hγ D) (fun _ => Rate.slice_le _ measurableSet_Ioi _)

theorem high_zero (b : Angular) (γ D : ℝ) (he : energy p ≤ 2*R^2) :
    (highRate b γ D R).pair.frequency p = 0 := by
  change (∫ σ, highRate b γ D R (p,σ) ∂surface) = 0
  simp [highRate,Rate.above_eq,before,not_lt.mpr he]

theorem high_le (hb : b.Cutoff) (hγ : 0 < γ) (D R : ℝ) (p : Pair) :
    (highRate b γ D R).pair.frequency p ≤ speed p ^ γ * b.mass := by
  rw [← hard_frequency b hγ]
  exact integral_mono ((high_bounded hb hγ D R).integrable p) (hard_integrable hb hγ p)
    (fun σ => (Rate.slice_le _ measurableSet_Ioi (p,σ)).trans (Rate.slice_le _ measurableSet_Iic _))

def peak (p : Pair) := max (‖p.1‖^2) (‖p.2‖^2)

theorem peak_bounds (p : Pair) : 0 ≤ peak p ∧ energy p ≤ 2 * peak p := by
  unfold peak energy
  have hx := le_max_left (‖p.1‖^2) (‖p.2‖^2)
  have hy := le_max_right (‖p.1‖^2) (‖p.2‖^2)
  exact ⟨(sq_nonneg _).trans hx,by linarith⟩

theorem peak_power (hγ : 0 < γ) (hγ' : γ ≤ 1) (p : Pair) :
    speed p ^ γ ≤ 2 * (peak p)^(γ/2) := by
  unfold peak
  rcases le_total (‖p.2‖^2) (‖p.1‖^2) with he|he
  · rw [max_eq_left he]
    exact ordered_power hγ hγ' he
  rw [max_eq_right he,← speed_swap p]
  exact ordered_power (p := p.swap) hγ hγ' he

theorem peak_window (he : 2*R^2 < energy p) :
    peak p ≤ energyWindow R p.1 + energyWindow R p.2 := by
  have h : R^2/2 < peak p := by linarith [(peak_bounds p).2,sq_nonneg R]
  have ht : tailEnergy R (peak p) = peak p := if_pos h
  rw [← ht]
  unfold peak energyWindow
  rcases le_total (‖p.2‖^2) (‖p.1‖^2) with hy|hy
  · rw [max_eq_left hy]
    exact le_add_of_nonneg_right (window_nonneg R p.2)
  rw [max_eq_right hy]
  exact le_add_of_nonneg_left (window_nonneg R p.1)

theorem high_speed (hγ : 0 < γ) (hγ' : γ ≤ 1) (hR : 1 ≤ R) (he : 2*R^2 < energy p) :
    speed p ^ γ ≤ 2 * (energyWindow R p.1 + energyWindow R p.2) := by
  have hm : 1 ≤ peak p := by nlinarith [(peak_bounds p).2]
  exact (peak_power hγ hγ' p).trans (mul_le_mul_of_nonneg_left
    ((Real.rpow_le_self_of_one_le hm (by linarith : γ/2 ≤ 1)).trans (peak_window he))
    (by norm_num))

end FengWangKac.Boltzmann
