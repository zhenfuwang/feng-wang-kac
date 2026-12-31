import FengWangKac.BoltzmannHSEadTail

/-! # From a dyadic tail to all smaller radii -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open Fisher.LocalCap Fisher.LocalCap.Nested.Endpoint
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

theorem dyadic (hr : 0 < r) (hs : r ≤ scale 1 n) :
    ∃ j, r ≤ scale 1 (j+n) ∧ scale 1 (j+n) ≤ 2*r := by
  have h₀ := (scale_antitone zero_lt_one (Nat.zero_le n)).trans_eq (scale_zero _)
  obtain ⟨i,h₁,h₂⟩ := exists_nat_pow_near_of_lt_one hr (hs.trans h₀)
    (by norm_num : (0:ℝ)<1/2) (by norm_num)
  have hx : scale 1 (i+1) < r := by simpa [Nested.Endpoint.scale] using h₁
  have hi : n ≤ i := by
    by_contra! h
    exact hx.not_ge (hs.trans (scale_antitone zero_lt_one (show i+1 ≤ n from h)))
  refine ⟨i-n,?_⟩
  rw [Nat.sub_add_cancel hi]
  exact ⟨by simpa [Nested.Endpoint.scale] using h₂,by linarith [scale_succ 1 i]⟩

theorem compare_envelope (hf : Density f) (hm : 0 ≤ m) (hα : 0 ≤ α)
    (hr : 0 < r) (hs : r ≤ s) (h₂ : s ≤ 2*r) :
    envelope m α r f ≤ 2^α * envelope m α s f := by
  have hp := hr.trans_le hs
  have hz : r^(-α) ≤ (2:ℝ)^α*s^(-α) := by
    have he := Real.rpow_le_rpow_of_nonpos hp h₂ (neg_nonpos.mpr hα)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 2^α))
    rw [Real.mul_rpow (by norm_num) hr.le,← mul_assoc,
      ← Real.rpow_add (by norm_num : (0:ℝ)<2),add_neg_cancel,Real.rpow_zero,one_mul]
  refine sup_le hm fun x hx => le_trans ?_ (mul_le_mul_of_nonneg_left
    (at_le hf.integrable α hp hx) (by positivity))
  rw [series,series,powerAt,powerAt,← mul_assoc]
  exact mul_le_mul hz (setIntegral_mono_set hf.integrable.integrableOn
    (ae_of_all _ hf.nonneg) (ae_of_all _ fun _ h => closedBall_subset_closedBall hs h))
    (integral_nonneg hf.nonneg) (by positivity)

theorem below_tail (hf : Density (u t)) (hm : 0 ≤ m) (hα : 0 ≤ α)
    (hg : Summable (fun j => envelope m α (scale 1 j) (u t)))
    (hr : 0 < r) (hs : r ≤ scale 1 n) :
    envelope m α r (u t) ≤ 2^α * tail m α u n t := by
  obtain ⟨i,h₁,h₂⟩ := dyadic hr hs
  refine (compare_envelope hf hm hα hr h₁ h₂).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact ((summable_nat_add_iff n).mpr hg).le_tsum i (fun j _ => tail_nn hm hf α (j+n))

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
