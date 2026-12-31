import FengWangKac.BoltzmannHSUdLoss

/-! # Angular moments for the error away from the principal damping -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade.Third
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
def exponent (ν₀ : ℝ) := 1 + ν₀/2

theorem exponent_range (hν : ν₀ ∈ Ioo (0:ℝ) 2) :
    ν₀ < exponent ν₀ ∧ 1 ≤ exponent ν₀ ∧ exponent ν₀ < 2 := by
  unfold exponent
  constructor
  · linarith [hν.2]
  exact ⟨by linarith [hν.1],by linarith [hν.2]⟩

theorem min_bound (hs : 0 < s) (hh : 0 < h) (hp : p ∈ Icc (0:ℝ) 2) :
    min (s^2) (h^2) ≤ h^(2-p)*s^p := by
  rcases le_total s h with hi|hi
  · refine (min_le_left _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hs.le hi (sub_nonneg.mpr hp.2)) (by positivity : 0 ≤ s^p))
    rw [← Real.rpow_add hs,sub_add_cancel,Real.rpow_two]
  refine (min_le_right _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hh.le hi hp.1) (by positivity : 0 ≤ h^(2-p)))
  rw [← Real.rpow_add hh,sub_add_cancel,Real.rpow_two]

def angular (ν₀ s : ℝ) := 9260*s^2 + 864*s^(exponent ν₀)

theorem angular_int (hb : PowerAngles b β ν₀ (π/2) l D) :
    Integrable (angular ν₀) (angleMeasure b) := by
  have hi : Integrable (fun s => s^2) (angleMeasure b) := by
    simpa only [Real.rpow_two] using hb.moment hb.exponent.2
  exact (hi.const_mul _).add ((hb.moment (exponent_range hb.exponent).1).const_mul _)

theorem error_bound (hν : ν₀ ∈ Ioo (0:ℝ) 2) (hh : h ∈ Ioc 0 1)
    (hs : FoldAngle s) (M γ : ℝ) :
    error M h s * price γ ≤ (price γ*M^2 * h^(2-ν₀/2)) * angular ν₀ s := by
  obtain ⟨_,hp,hp'⟩ := exponent_range hν
  have hh₀ := hh.1
  have h₁ : h^2 ≤ h^(2-ν₀/2) := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2 (by linarith [hν.1])
  have h₂ : h*min (s^2) (h^2) ≤ h^(2-ν₀/2)*s^(exponent ν₀) := by
    refine (mul_le_mul_of_nonneg_left
      (min_bound hs.1 hh₀ ⟨zero_le_one.trans hp,hp'.le⟩) hh₀.le).trans_eq ?_
    rw [← mul_assoc,show h*h^(2-exponent ν₀) = h^(2-ν₀/2) by
      rw [show (2-ν₀/2:ℝ) = 1 + (2-exponent ν₀) by unfold exponent; ring,
        Real.rpow_add hh₀,Real.rpow_one]]
  have hw := price_nonneg γ
  unfold error angular
  linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ M^2*s^2*price γ),
    mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ M^2*price γ)]

end Appendix.ClassicalUpgrade.Third
end FengWangKac.Boltzmann
