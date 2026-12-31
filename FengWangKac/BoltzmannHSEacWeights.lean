import FengWangKac.BoltzmannHSEacStack

/-! # A summable comparison using a slightly stronger inverse power -/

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

variable {n i j : ℕ} {θ α μ e₀ R₀ : ℝ}
variable {F G' : Velocity → ℝ → ℝ} {ξ : ℕ → Velocity}

def potential (g : Velocity → ℝ) (α P : ℝ) (x : Velocity) (r : ℝ) :=
  r^(2*P-α) * (∫ v, weighted g x P r v)

theorem potential_bound (hα : 0 < α) (hp : 0 < P) (hu : α < 2*P)
    (hg : ∀ v, 0 ≤ g v) (hi : Integrable g) (hR : Radii g m α J) (n : ℕ) :
    ∃ K, Stack (potential g α P) m n K := by
  obtain ⟨M,_,h⟩ := weighted_bound hα hp hu
  refine ⟨(n:ℝ)*(M*J),Stack.bound _ (fun x hx s hs => ?_)⟩
  have he := h hg hi hs (x := x) (J := J)
    (fun r hr => hR x hx r (hs.trans_le hr)) s le_rfl
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ s^(2*P-α))).trans_eq ?_
  rw [mul_left_comm,← Real.rpow_add hs,sub_add_sub_cancel,sub_self,
    Real.rpow_zero,mul_one]

theorem potential_step (hp : 0 < P) (hg : ∀ v, 0 ≤ g v) (hi : Integrable g)
    (hG : 1 ≤ G) (hu : 2^P * G^(α-2*P) ≤ 1/2)
    (x : Velocity) (hr : 0 < r) :
    potential g α P x r ≤
      G^α * series g α x (G*r) + (1/2)*potential g α P x (G*r) := by
  have hp' := zero_lt_one.trans_le hG
  have hx := mul_pos hp' hr
  have hz : 0 ≤ ∫ v, weighted g x P (G*r) v :=
    integral_nonneg fun v => mul_nonneg (hg v) (Clipped.inverse_pos hx _ _).le
  have he := double hg hi hr hx hp x
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ r^(2*P-α))).trans ?_
  rw [mul_add]
  refine add_le_add (le_of_eq ?_) ?_
  · rw [series,powerAt,Real.mul_rpow hp'.le hr.le,← mul_assoc,← mul_assoc,
      ← mul_assoc,← Real.rpow_add hr,← Real.rpow_add hp',add_neg_cancel,
      Real.rpow_zero,one_mul]
    congr 2
    ring
  have hh : 0 ≤ potential g α P x (G*r) := mul_nonneg (by positivity) hz
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hu hh)
  rw [potential,Real.mul_rpow hp'.le hr.le,mul_assoc,← mul_assoc (G^(α-2*P)),
    ← mul_assoc (G^(α-2*P)),← Real.rpow_add hp',sub_add_sub_cancel,sub_self,
    Real.rpow_zero,one_mul]
  ring

theorem potential_stack (hα : 0 < α) (hp : 0 < P) (hu : α < 2*P) :
    ∃ N > (0:ℝ), ∀ ⦃g : Velocity → ℝ⦄ ⦃m J K : ℝ⦄ ⦃n : ℕ⦄, 0 ≤ m →
      (∀ v, 0 ≤ g v) → Integrable g → Radii g m α J → Stack (series g α) m n K →
        Stack (potential g α P) m n (N*K) := by
  obtain ⟨G,hG,h⟩ := scale_choice hu
  have hG' := zero_lt_one.trans_le hG
  refine ⟨2*G^α,by positivity,?_⟩
  intro g m J K n hm hg hi hR hK
  rw [mul_assoc]
  apply Stack.absorb hm (potential_bound hα hp hu hg hi hR n)
  · intro R _ h' s hs ξ hx
    have hh := Finset.sum_le_sum fun i (_ : i ∈ Finset.range n) =>
      potential_step hp hg hi hG h (α := α) (ξ i) (scale_pos hs i)
    refine hh.trans ?_
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,one_div,div_eq_inv_mul]
    simp_rw [← scale_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hK _ (mul_pos hG' hs) ξ hx) (by positivity))
      (mul_le_mul_of_nonneg_left (h' _ (mul_pos hG' hs) ξ hx) (by positivity))
  intro x r hr
  exact mul_nonneg (by positivity)
    (integral_nonneg fun v => mul_nonneg (hg v) (Clipped.inverse_pos hr _ _).le)

end Nested.Endpoint
end Fisher.LocalCap
end FengWangKac.Boltzmann
