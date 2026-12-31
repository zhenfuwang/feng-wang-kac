import FengWangKac.BoltzmannHSEaaSum

/-! # Absorb the Hardy stack with one fixed ratio of radii -/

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


namespace Nested.Endpoint
variable {H J G P Q V W' I k ι : ℝ}

variable {n i j : ℕ} {θ α : ℝ}

theorem absorption (hP : 0 < P) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hm : 1 ≤ m) (hN : 0 < N) (hQ : 0 < Q) (hI : 0 ≤ I) (hν : ν₀ < 1)
    (hH : H = (1+4*2^ν₀*Q*N)*m^11)
    (h : I ≤ (1/(4*H))^(-ν₀)*K +
      2^ν₀*(Q*m^11*(H*(P+D)+(N*I+N*I)/H))) :
    I ≤ 2*(1+4*2^ν₀*Q*N)*(4*K+2^ν₀*Q*(P+1))*m^22*(1+D) := by
  have h₀ := zero_lt_one.trans_le hm
  have h₁ : 1 ≤ H := by
    rw [hH]
    exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity))
      (one_le_pow₀ hm)
  have hh := zero_lt_one.trans_le h₁
  have hs : (1/(4*H))^(-ν₀) ≤ 4*H := by
    rw [one_div,Real.inv_rpow (by positivity),Real.rpow_neg (by positivity),inv_inv]
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith) hν.le).trans_eq (Real.rpow_one _)
  have hz : 2^ν₀*(Q*m^11*((N*I+N*I)/H)) ≤ I/2 := by
    rw [← mul_le_mul_iff_left₀ hh]
    have he : 2^ν₀*(Q*m^11*((N*I+N*I)/H))*H = 2^ν₀*(Q*m^11*(N*I+N*I)) := by
      field_simp
    rw [he,hH]
    linarith only [show 0 ≤ I*m^11 by positivity]
  have hx : 4*H*K ≤ 4*H*K*m^11*(1+D) := by
    exact (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hm)).trans
      (le_mul_of_one_le_right (by positivity) (by linarith))
  have hq : P+D ≤ (P+1)*(1+D) := by linarith only [mul_nonneg hP.le hD,zero_le_one (α := ℝ)]
  have he := mul_le_mul_of_nonneg_left hq (show 0 ≤ 2^ν₀*Q*m^11*H by positivity)
  calc
    _ ≤ 2*H*(4*K+2^ν₀*Q*(P+1))*m^11*(1+D) := by
      linarith only [h,hz,he,hx,mul_le_mul_of_nonneg_right hs hK]
    _ = _ := by rw [hH]; ring

theorem sum_bound (hf : LogSlice f c C a A L) (hi : information f ≤ K)
    (hν : 0 < ν₀) (hu : ν₀ < 1) (hP : 0 < P) (hD : 0 ≤ D)
    (hm : 1 ≤ m) (hN : 0 < N) (hQ : 0 < Q)
    (hH : H = (1+4*2^ν₀*Q*N)*m^11) (hs : s = 1/(4*H))
    (h : powerSum (FisherAt f) x ν₀ s n ≤
      Q*m^11*(H*(P+D)+(N*total (FisherAt f) x ν₀ (scale s n)+
        N*total (FisherAt f) x ν₀ (scale s n))/H)) :
    total (FisherAt f) x ν₀ (scale s n) ≤
      2*(1+4*2^ν₀*Q*N)*(4*|K|+2^ν₀*Q*(P+1))*m^22*(1+D) := by
  have hp := zero_lt_one.trans_le hm
  have hs' : 0 < s := by rw [hs,hH]; positivity
  have hh := (profiles (fisherAt_pos hf.density) (fisherAt_int hf) hν hs' x n).2
  refine absorption hP hD (abs_nonneg K) hm hN hQ
    (total_nonneg (fisherAt_pos hf.density) x ν₀ (scale_pos hs' _)) hu hH (hh.trans ?_)
  rw [← hs]
  exact add_le_add (mul_le_mul_of_nonneg_left
    ((fisherAt_integral hf).trans_le (hi.trans (le_abs_self K))) (by positivity))
    (mul_le_mul_of_nonneg_left h (by positivity))

end Nested.Endpoint
end Fisher.LocalCap
end FengWangKac.Boltzmann
