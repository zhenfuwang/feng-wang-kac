import FengWangKac.BoltzmannHSEmShell

/-! # Polynomial dependence of the partner aperture on the velocity -/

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

theorem dilate (h : Parameters 1 K B T r E) (hX : 1 ≤ m) :
    Parameters m K B T (r/m^2) (E*m) := by
  have hT := h.truncation
  have hr := h.aperture.1
  have hE := h.radius
  have hm := zero_lt_one.trans_le hX
  have hl : r/m^2 ≤ r := div_le_self hr.le (one_le_pow₀ hX)
  refine ⟨hT,by positivity,?_,h.moments,⟨by positivity,hl.trans h.aperture.2⟩,?_⟩
  · have hi := mul_le_mul_of_nonneg_right h.high hm.le
    linarith only [hi,hX,mul_le_mul_of_nonneg_left hX hT.le]
  have h₁ : (π*4/3)*(r/m^2)^3 ≤ (π*4/3)*r^3 := by gcongr
  have h₂ : 12*π*(r/m^2)^2*((E*m)^3/3) ≤ 12*π*r^2*(E^3/3) := by
    calc
      _ = 12*π*r^2*(E^3/3)/m := by field_simp
      _ ≤ _ := div_le_self (by positivity) hX
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hT.le) h.small
  unfold coneCost
  linarith only [h₁,h₂]

theorem factor_bound (hγ : VerySoft γ) (hE : 1 ≤ E) (hX : 1 ≤ m) :
    ((E*m)^γ)⁻¹ ≤ E^3*m^4 := by
  have hn := one_le_mul_of_one_le_of_one_le hE hX
  rw [← Real.rpow_neg (zero_le_one.trans hn)]
  have he := Real.rpow_le_rpow_of_exponent_le hn
    (show -γ ≤ ((3:ℕ):ℝ) by push_cast; linarith [hγ.1])
  rw [Real.rpow_natCast,mul_pow] at he
  exact he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (by decide))
    (pow_nonneg (zero_le_one.trans hE) _))

open Continuation.Critical

def ballCost (B : ℝ) := |B| + geo 1

theorem ballCost_pos (B : ℝ) : 0 < ballCost B :=
  add_pos_of_nonneg_of_pos (abs_nonneg _) (geo_pos zero_lt_one)

theorem ball (hf : PositiveDensity f) (hB : Expected volume (fun v => f v^3) B)
    (hr : 0 < r) (v₀ : Velocity) :
    (∫ v in closedBall v₀ r, f v) ≤ ballCost B*r^2 := by
  have h := mass_upper hf hB zero_lt_one hr v₀
  rw [one_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (add_le_add (le_abs_self B) le_rfl) (sq_nonneg _))

def error (K B E r : ℝ) :=
  |K| + ballCost B*(1+E)^2*|K| + ballCost B/r^2 + 1/r^2

theorem error_nonneg (K B E r : ℝ) : 0 ≤ error K B E r := by
  have h := ballCost_pos B
  unfold error
  positivity

end Two
end Fisher.LocalCap
end FengWangKac.Boltzmann
