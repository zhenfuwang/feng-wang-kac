import FengWangKac.BoltzmannWeightedCapWindows

/-! # Polynomial choice of physical and angular radii at large velocity -/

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
namespace Polynomial
open PowerWeight.Retained
variable (j₀ : ℕ)

theorem geometric_small (hα : 0 < α) :
    ∃ P > (0:ℝ), ∀ s > (0:ℝ), ∀ n,
      (∑ i ∈ Finset.range n, (scale s i)^α) ≤ P*s^α := by
  obtain ⟨P,hP,hp⟩ := geometric hα
  refine ⟨P,hP,fun s hs n => ?_⟩
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (hp 1 ⟨zero_lt_one,le_rfl⟩ n)
    (Real.rpow_nonneg hs.le α))
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← Real.mul_rpow (scale_pos zero_lt_one _).le hs.le,mul_comm,← scale_mul,mul_one]

/-- A window dilation of order k+33 offsets the two existing polynomial
losses of orders 11 and 22. The physical radius is chosen smaller still. -/
theorem radii (hE : 1 ≤ E) (hu : ν₀ < 1) :
    ∃ L : ℕ, ∃ A ≥ (1:ℝ), ∀ m ≥ (1:ℝ),
      let s := (A*m^L)⁻¹
      let H := m^(j₀+33)
      0 < s ∧ s ≤ 1 ∧ H*s ≤ 1/4 ∧ (1+E*m)*(H*s) ≤ 1 ∧
        m^(2*(j₀+22))*s^(1-ν₀) ≤ 1 := by
  have ha := sub_pos.mpr hu
  obtain ⟨N,hN⟩ := exists_nat_ge (((2*(j₀+22):ℕ):ℝ)/(1-ν₀))
  let L := N+(j₀+34)
  let A := 4*(1+E)
  have hA : 1 ≤ A := by unfold A; linarith
  have h₀ := zero_lt_one.trans_le hA
  refine ⟨L,A,hA,fun m hm => ?_⟩
  have hh := zero_lt_one.trans_le hm
  have hM : 1 ≤ m^L := one_le_pow₀ hm
  have hP : 4*m^(j₀+33) ≤ A*m^L := by
    have hL : j₀+33 ≤ L := by unfold L; omega
    exact mul_le_mul (by unfold A; linarith) (pow_le_pow_right₀ hm hL)
      (by positivity) h₀.le
  have hR : (1+E*m)*m^(j₀+33) ≤ A*m^L := by
    have hL : j₀+34 ≤ L := by unfold L; omega
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm hL) h₀.le)
    rw [show j₀+34 = j₀+33+1 by omega,pow_succ m (j₀+33),← mul_assoc,mul_right_comm A]
    exact mul_le_mul_of_nonneg_right (by unfold A; nlinarith) (by positivity)
  dsimp only
  refine ⟨by positivity,inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le hA hM),?_,?_,?_⟩
  · rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hP]
  · rwa [← mul_assoc,← div_eq_mul_inv,div_le_one (by positivity)]
  rw [Real.inv_rpow (by positivity),← div_eq_mul_inv,div_le_one (by positivity)]
  have hx : ((2*(j₀+22):ℕ):ℝ) ≤ (L:ℝ)*(1-ν₀) := by
    have hL : N ≤ L := by unfold L; omega
    exact ((div_le_iff₀ ha).mp hN).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hL) ha.le)
  refine le_trans ?_ (Real.rpow_le_rpow (by positivity)
    (le_mul_of_one_le_left (by positivity : 0 ≤ m^L) hA) ha.le)
  rw [← Real.rpow_natCast_mul hh.le]
  simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hm hx

end Polynomial
end Nested.Endpoint
end Fisher.LocalCap
end FengWangKac.Boltzmann
