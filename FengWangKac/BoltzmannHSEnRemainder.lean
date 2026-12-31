import FengWangKac.BoltzmannHSEnScale

/-! # Bounding the localization errors using a tentative mass estimate -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.LocalCap
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {v₀ v w x y z X Y Z U D' : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : Pair} {b : Angular} {W : Pair → ℝ} {S : Shell}


namespace Nested
variable {H J G P Q V W' I j k ι : ℝ}

open Two (ballCost ballCost_pos ball)

def firstCost (K B E : ℝ) := |K| + ballCost B*(1+E)^2*|K|

def massCost (E r : ℝ) := 1/r^2 + (1+E)^3/r^2

theorem first_nonneg (K B E : ℝ) : 0 ≤ firstCost K B E := by
  have := ballCost_pos B
  unfold firstCost
  positivity

theorem mass_nonneg (hE : 0 < E) (r : ℝ) : 0 ≤ massCost E r := by
  unfold massCost
  positivity

theorem first_error (hf : LogSlice f c C a A L)
    (hB : Expected volume (fun v => f v^3) B) (hi : information f ≤ K)
    (hδ : δ ∈ Ioc (0:ℝ) (1/4)) (hE : 0 < E) (hm : 1 ≤ m) (v₀ : Velocity) :
    δ^2 * information f + (∫ v in closedBall v₀ ((1+E*m)*δ), f v) * information f ≤
      firstCost K B E * (m^4*δ) := by
  have hp := zero_lt_one.trans_le hm
  have hd := hδ.1
  have hu : δ ≤ 1 := hδ.2.trans (by norm_num)
  have hI : 0 ≤ information f :=
    mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)
  have hi' := hi.trans (le_abs_self K)
  have hcost := ballCost_pos B
  have hd₂ : δ^2 ≤ δ := sq_le hd.le hu

  have h₁ : δ^2 * information f ≤ |K| * (m^4*δ) := by
    rw [mul_comm]
    exact mul_le_mul hi' (hd₂.trans (le_mul_of_one_le_left hd.le (one_le_pow₀ hm)))
      (sq_nonneg _) (abs_nonneg _)
  have h₂ : (∫ v in closedBall v₀ ((1+E*m)*δ), f v) * information f ≤
      ballCost B*(1+E)^2*|K| * (m^4*δ) := by
    have hx : 1+E*m ≤ (1+E)*m := by linarith
    have hy : (1+E*m)^2 ≤ (1+E)^2*m^4 := by
      have he := pow_le_pow_left₀ (by positivity) hx 2
      rw [mul_pow] at he
      exact he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm (by decide))
        (sq_nonneg _))
    refine (mul_le_mul (ball hf.density hB (by positivity) v₀) hi' hI
      (by positivity)).trans ?_
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul hy hd₂ (sq_nonneg _) (by positivity)) hcost.le)
      (abs_nonneg K)).trans_eq (by ring)

  conv_rhs => rw [firstCost,add_mul]
  exact add_le_add h₁ h₂

theorem scaled_remainder {r₀ : ℝ} (hf : LogSlice f c C a A L)
    (hB : Expected volume (fun v => f v^3) B) (hi : information f ≤ K)
    (hν : ν₀ < 1) (hs : 0 < s) (h₀ : r₀ ≤ s) (hδ : H*s ≤ 1/4)
    (hE : 0 < E) (hr : 0 < r) (hm : 1 ≤ m) (hH : 1 ≤ H)
    (hg : Growth f x r₀ (2+ν₀) J) (hJ : 0 ≤ J) :
    (∫ p, remainder f x s H⁻¹ (H*s) (r/m^2) (E*m) p) ≤
      firstCost K B E * (m^4*(H*s)) + massCost E r * m^7 * (J/H*s^ν₀) := by
  have hq := zero_lt_one.trans_le hH
  rw [remainder_integral hf,add_assoc (_+_)]
  refine add_le_add (first_error hf hB hi ⟨mul_pos hq hs,hδ⟩ hE hm x) ?_
  conv_rhs => rw [massCost,add_mul,add_mul]
  exact add_le_add (small_mass hs h₀ hr hm hH hg hJ) (wide_mass hν hs h₀ hE hr hm hH hg hJ)

end Nested
end Fisher.LocalCap
end FengWangKac.Boltzmann
