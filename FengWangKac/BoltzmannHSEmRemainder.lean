import FengWangKac.BoltzmannHSEmGeometry

/-! # Converting the inverse-cubic charge into a vanishing remainder -/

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


namespace Two

theorem scaled_remainder (hf : LogSlice f c C a A L)
    (hB : Expected volume (fun v => f v^3) B) (hi : information f ≤ K)
    (hδ : δ ∈ Ioc (0:ℝ) (1/4)) (hE : 0 < E) (hr : 0 < r) (hm : 1 ≤ m)
    (v₀ : Velocity) :
    (∫ p, remainder f v₀ δ (r/m^2) (E*m) p) ≤ error K B E r * (m^4*δ) := by
  have hp := zero_lt_one.trans_le hm
  have hd := hδ.1
  have hu : δ ≤ 1 := hδ.2.trans (by norm_num)
  have hI : 0 ≤ information f :=
    mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)
  have hi' := hi.trans (le_abs_self K)
  have hcost := ballCost_pos B
  have hd₂ : δ^2 ≤ δ := sq_le hd.le hu
  have hd₄ : δ^4 ≤ δ := by
    calc
      _ = δ^2*δ^2 := by ring
      _ ≤ δ*δ := by gcongr
      _ ≤ δ := by simpa [sq] using hd₂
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
  have h₃ : 1/(δ^3*(r/m^2)^2) * (∫ v in closedBall v₀ (δ^2), f v) ≤
      ballCost B/r^2 * (m^4*δ) := by
    refine (mul_le_mul_of_nonneg_left (ball hf.density hB (pow_pos hd 2) v₀)
      (by positivity : 0 ≤ 1/(δ^3*(r/m^2)^2))).trans_eq ?_
    field_simp
  have h₄ : δ^4/(r/m^2)^2 ≤ 1/r^2 * (m^4*δ) := by
    exact (div_le_div_of_nonneg_right hd₄ (by positivity : 0 ≤ (r/m^2)^2)).trans_eq
      (by field_simp)
  rw [remainder_integral hf]
  exact (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄).trans_eq (by unfold error; ring)

end Two
end Fisher.LocalCap
end FengWangKac.Boltzmann
