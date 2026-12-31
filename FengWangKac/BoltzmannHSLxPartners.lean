import FengWangKac.BoltzmannHSLxErrors
import FengWangKac.BoltzmannHSEwWork
import FengWangKac.BoltzmannRelaxationPartner

/-! # Uniform convolution bound for the weighted Fisher errors -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.Weighted
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {v w x y z : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {q p : Pair} {b : Angular} {W : Pair → ℝ} {S : Shell}


def reduced (γ : ℝ) := (γ-3)/2

theorem reduced_soft (hγ : VerySoft γ) : VerySoft (reduced γ) := by
  unfold reduced
  exact ⟨by linarith [hγ.1],by linarith [hγ.2]⟩

def partnerPrice (γ : ℝ) (f : Velocity → ℝ) (v w : Velocity) :=
  Relaxation.weight 4 f w + (speed (v,w) ^ (reduced γ+2)) ^ 2 * f w

def partnerMean (γ : ℝ) (f : Velocity → ℝ) :=
  Relaxation.moment 4 f + Relaxation.radialCost (reduced γ) (cubicCap f)

theorem partner_expected (hf : Datum f C a L) (hγ : VerySoft γ) (v : Velocity) :
    Expected volume (partnerPrice γ f v) (partnerMean γ f) := by
  have hh : Expected volume (Relaxation.weight 4 f) (Relaxation.moment 4 f) :=
    ⟨Relaxation.weight_int hf.slice (by decide),le_rfl⟩
  have hB : Expected volume (fun z => f z^3) (cubicCap f) :=
    cubic_of_energy hf.slice ⟨amplitude_energy_int hf.slice,le_rfl⟩
  exact hh.add (Relaxation.singular_mean hf.density hf.smooth.continuous.measurable
    (reduced_soft hγ) hB v)

theorem size_near (hs : speed (v,w) ≤ 1) : pairSize (v,w)^2 ≤ 9 * weight v := by
  have ht : ‖w‖ ≤ ‖v‖+1 := by
    have he : ‖w-v‖ ≤ 1 := by rw [norm_sub_rev]; exact hs
    linarith [norm_sub_le_norm_sub_add_norm_sub w v 0,
      show ‖w-0‖ = ‖w‖ by simp,show ‖v-0‖ = ‖v‖ by simp]
  have hh : ‖w‖^2 ≤ 2*(1+‖v‖^2) :=
    (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans (by linarith [sq_nonneg (‖v‖-1)])
  rw [weight,show 9*(1+‖v‖^2)^2 = (3*(1+‖v‖^2))^2 by ring]
  refine pow_le_pow_left₀ (pairSize_pos _).le ?_ _
  simp only [pairSize,energy]
  linarith

theorem size_far (v w : Velocity) : pairSize (v,w)^2 ≤ weight v * bracket w^4 := by
  rw [weight,show 4 = 2*2 by decide,pow_mul,bracket_sq,← mul_pow]
  refine pow_le_pow_left₀ (pairSize_pos _).le ?_ _
  simp only [pairSize,energy]
  linarith [mul_nonneg (sq_nonneg ‖v‖) (sq_nonneg ‖w‖)]

def pairMultiplier (γ : ℝ) (p : Pair) := speed p ^ γ * major p * speed p ^ 2

theorem multiplier_identity (γ : ℝ) (p : Pair) :
    pairMultiplier γ p = pairSize p^2 * (speed p ^ γ * (speed p^2+speed p)) := by
  rw [pairMultiplier,mul_assoc,major_speed,mul_left_comm]

theorem multiplier_near (γ : ℝ) (hh : speed (v,w) ≤ 1) :
    pairMultiplier γ (v,w) ≤ 18 * weight v * (speed (v,w) ^ (reduced γ+2))^2 := by
  have hn := weight_pos v
  rcases (speed_nonneg (v,w)).eq_or_lt with hz|hz
  · rw [pairMultiplier,← hz,zero_pow (by decide : 2 ≠ 0),mul_zero]
    positivity
  have he : speed (v,w)^γ * speed (v,w) = (speed (v,w) ^ (reduced γ+2))^2 := by
    rw [← Real.rpow_natCast (speed (v,w) ^ (reduced γ+2)) 2,← Real.rpow_mul hz.le,
      show (reduced γ+2)*↑(2:ℕ) = γ+1 by unfold reduced; push_cast; ring,
      Real.rpow_add hz,Real.rpow_one]
  have ht : speed (v,w)^γ * (speed (v,w)^2 + speed (v,w)) ≤
      2 * (speed (v,w) ^ (reduced γ+2))^2 := by
    rw [← he]
    linarith only [mul_le_mul_of_nonneg_left
      (show speed (v,w)^2 ≤ speed (v,w) by nlinarith) (Real.rpow_nonneg hz.le γ)]
  rw [multiplier_identity]
  exact (mul_le_mul (size_near hh) ht (by positivity) (by positivity)).trans_eq (by ring)

theorem multiplier_far (hγ : VerySoft γ) (hh : 1 ≤ speed (v,w)) :
    pairMultiplier γ (v,w) ≤ 18 * weight v * bracket w^4 := by
  have hs := zero_lt_one.trans_le hh
  have he : speed (v,w)^γ * speed (v,w)^2 ≤ 1 := by
    rw [← Real.rpow_two,← Real.rpow_add hs]
    exact Real.rpow_le_one_of_one_le_of_nonpos hh (by linarith [hγ.2])
  have ht : speed (v,w)^γ * (speed (v,w)^2 + speed (v,w)) ≤ 18 := by
    linarith only [he,mul_le_mul_of_nonneg_left
      (show speed (v,w) ≤ speed (v,w)^2 by nlinarith) (Real.rpow_nonneg hs.le γ)]
  have hv := weight_pos v
  rw [multiplier_identity]
  exact (mul_le_mul (size_far v w) ht (by positivity) (by positivity)).trans_eq (by ring)

theorem partner_pointwise (hf : PositiveDensity f) (hγ : VerySoft γ) (v w : Velocity) :
    pairMultiplier γ (v,w) * f w ≤ 18 * weight v * partnerPrice γ f v w := by
  have hv := weight_pos v
  have hw := hf.pos w
  have ha := Relaxation.weight_nonneg hf 4 w
  rw [partnerPrice,mul_add]
  rcases le_total (speed (v,w)) 1 with hh|hh
  · exact le_add_of_nonneg_of_le (by positivity)
      ((mul_le_mul_of_nonneg_right (multiplier_near γ hh) hw.le).trans_eq (mul_assoc _ _ _))
  exact le_add_of_le_of_nonneg
    ((mul_le_mul_of_nonneg_right (multiplier_far hγ hh) hw.le).trans_eq
      (mul_assoc _ _ _)) (by positivity)

end Fisher.Weighted
end FengWangKac.Boltzmann
