import FengWangKac.BoltzmannHSUfTail

/-! # From second differences to subunit Hölder exponents -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade.HigherOrder
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
open Third
variable {n k j i : ℕ} {d : ℕ} {X₀ : Frame} {u₀ : Velocity}
variable {xs ys zs : List Velocity}

def price (M B α : ℝ) := max (4*M) (B/(2-2^α))

theorem price_nonneg (hm : 0 ≤ M) (B α : ℝ) : 0 ≤ price M B α :=
  le_max_of_le_left (by positivity)

theorem price_step (ha : α < 1) (M B : ℝ) :
    price M B α * 2^α + B ≤ 2*price M B α := by
  have ht : (2:ℝ)^α < 2 := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt
      (by norm_num : (1:ℝ) < 2) ha
  have hi : B/(2-2^α) ≤ price M B α := le_max_right _ _
  rw [div_le_iff₀ (sub_pos.mpr ht)] at hi
  linarith

theorem dyadic_step (hs : Size k M f) (hg : Gain 2 σ B f)
    (hB : 0 ≤ B) (ha : α < 1) (hα : α ≤ σ) (n : ℕ) (hh : h ∈ Ioc (0:ℝ) 1)
    (hi : 1 ≤ 2^n*h) (hx : ‖x‖ ≤ h) (v : Velocity) :
    |inc x f v| ≤ price M B α*h^α := by
  induction n generalizing h x with
  | zero =>
    rw [pow_zero,one_mul] at hi
    rw [le_antisymm hh.2 hi,Real.one_rpow,mul_one]
    have hM := (abs_nonneg _).trans (hs.bound v)
    exact (abs_sub _ _).trans ((add_le_add (hs.bound (v+x)) (hs.bound v)).trans
      (le_max_of_le_left (by linarith)))
  | succ n ih =>
    have hp := hh.1
    have hM := (abs_nonneg _).trans (hs.bound v)
    rcases le_total 1 (2*h) with ht|ht
    · have hu := Real.self_le_rpow_of_le_one hp.le hh.2 ha.le
      have hz : 4*M ≤ price M B α := le_max_left _ _
      have he := mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul_of_nonneg_left hu zero_le_two)) hM
      exact (abs_sub _ _).trans ((add_le_add (hs.bound _) (hs.bound _)).trans
        (by linarith only [he,mul_le_mul_of_nonneg_right hz (by positivity : 0 ≤ h^α)]))
    have hj := ih (h := 2*h) ⟨by positivity,ht⟩
      (by rw [pow_succ,mul_assoc] at hi; exact hi)
      (show ‖x+x‖ ≤ 2*h from (norm_add_le _ _).trans (by linarith))
    have hk := (hg.two hh hx hx v).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp hh.2 hα) hB)
    have he : inc x f v + inc x f v = inc (x+x) f v - inc x (inc x f) v := by
      simp only [inc,add_assoc]
      ring
    have hv := (abs_sub _ _).trans (add_le_add hj hk)
    rw [← he,← two_mul,abs_mul,abs_of_pos (show (0:ℝ) < 2 from two_pos),
      Real.mul_rpow zero_le_two hh.1.le] at hv
    linarith only [hv,mul_le_mul_of_nonneg_right (price_step ha M B) (by positivity : 0 ≤ h^α)]

theorem Gain.first (hg : Gain 2 σ B f) (hs : Size k M f)
    (hB : 0 ≤ B) (ha : α < 1) (hα : α ≤ σ) :
    Shift 0 α (price M B α) f := by
  apply shift_unweighted
  intro h x hh hx v
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/h) (by norm_num : (1:ℝ) < 2)
  exact dyadic_step hs hg hB ha hα n hh ((div_lt_iff₀ hh.1).mp hn).le hx v

end Appendix.ClassicalUpgrade.HigherOrder
end FengWangKac.Boltzmann
