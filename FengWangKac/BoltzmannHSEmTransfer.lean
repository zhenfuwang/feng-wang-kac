import FengWangKac.BoltzmannHSEmFlux

/-! # Controlling the transverse mean while retaining its mass weight -/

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

theorem split_power (hd : 0 < δ) (t : ℝ) :
    δ*t^12 ≤ t^14 + δ^7 := by
  rcases le_total δ (t^2) with h|h
  · refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ t^12)).trans ?_
    rw [← pow_add]
    exact le_add_of_nonneg_right (by positivity)
  refine le_add_of_nonneg_of_le (by positivity) ?_
  have hp := pow_le_pow_left₀ (sq_nonneg _) h 6
  rw [← pow_mul] at hp
  exact (mul_le_mul_of_nonneg_left hp hd.le).trans_eq (by ring)

theorem gradient_square (hd : 0 < δ) (hr : 0 < r) (t : ℝ) :
    256 * (7*t^6/(δ*r))^2 ≤
      16384 * (t^14 * (1/(δ^3*r^2)) + δ^4/r^2) := by
  calc
    _ = (12544 * (δ*t^12)) / (δ^3*r^2) := by field_simp; ring
    _ ≤ (16384 * (t^14 + δ^7)) / (δ^3*r^2) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith only [split_power hd t,show 0 ≤ δ*t^12 by positivity]
    _ = _ := by field_simp

def variance (v w Z : Velocity) (δ : ℝ) := ‖v+w-Z‖^2 + δ^2*‖v‖^2 + ‖w‖^2

theorem variance_nonneg (v w Z : Velocity) (δ : ℝ) : 0 ≤ variance v w Z δ := by
  unfold variance
  positivity

theorem distance_sq (v w Z : Velocity) (he : e ∈ HSL.cap (d:Velocity) δ) :
    ‖cross d Z - cross e v‖^2 ≤ 8*variance v w Z δ := by
  have h := (cross_approx v w Z he).trans
    (show _ ≤ ‖v+w-Z‖ + δ*‖v‖ + 2*‖w‖ by linarith [norm_nonneg w])
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    ((triple_sq _ _ _).trans_eq (by unfold variance; ring))

theorem target_le (v w Z : Velocity) (he : e ∈ HSL.cap (d:Velocity) δ) :
    ‖cross e v‖^2 ≤ 2 * ‖cross d Z‖^2 + 16 * variance v w Z δ := by
  have h₁ : ‖cross e v‖ ≤ ‖cross d Z‖ + ‖cross d Z - cross e v‖ := by
    simpa using norm_sub_le (cross d Z) (cross d Z - cross e v)
  linarith only [pow_le_pow_left₀ (norm_nonneg _) h₁ 2, distance_sq v w Z he,
    sq_nonneg (‖cross d Z‖-‖cross d Z - cross e v‖)]

theorem transverse (v w Z : Velocity) (hd : 0 < δ) (hr : 0 < r)
    (he : e ∈ HSL.cap (d:Velocity) δ) :
    bump d δ e ^ 14 * (‖cross d Z‖^2 - 16384*(1/(δ^3*r^2))) ≤
      4 * (bump d δ e ^ 14 * ⟪cross e (v-w),cross d Z⟫_ℝ +
        2/r * gradient (cross d Z) d δ e) +
      16384 * (variance v w Z δ + δ^4/r^2) := by
  have hm : bump d δ e ^ 7 ∈ Icc (0:ℝ) 1 := by
    have h := bump_mem d e δ
    exact ⟨pow_nonneg h.1 _,pow_le_one₀ h.1 h.2⟩
  have ht := transfer (cross d Z) (cross d Z) (cross e (v-w)) hm
    (by rw [sub_self,norm_zero]; exact (norm_nonneg _).trans (cross_diff v w Z he))
    (cross_diff v w Z he) (gradient_control (cross d Z) hd hr he)
  simp only [← pow_mul,Nat.reduceMul] at ht
  have h := triple_sq ‖v+w-Z‖ (δ*‖v‖) ‖w‖
  have hn := variance_nonneg v w Z δ
  unfold variance at hn ⊢
  linarith only [ht,h,hn,gradient_square hd hr (bump d δ e)]

end Two
end Fisher.LocalCap
end FengWangKac.Boltzmann
