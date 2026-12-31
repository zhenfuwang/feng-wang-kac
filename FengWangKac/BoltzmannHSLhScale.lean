import FengWangKac.BoltzmannHSLhMass

/-! # Conversion of strict mass decay to a weighted critical ball bound -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.Clipped
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

open Appendix.ClassicalUpgrade Higher
variable {i j : Fin 3} {ξ η₀ : Velocity} {Λ α η₁ κ n₀ : ℝ}
variable {u : ℝ → Velocity → ℝ}
variable {v₀ v w x y z X Y Z U D' : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : ℝ} {b : Angular} {W : Pair → ℝ} {S : Shell}


theorem interpolate {n : ℕ} (hn : κ + δ ≤ δ * n)
    (hr : r ∈ Ioc (0:ℝ) 1) (hx : 0 < M) (hm : 0 ≤ m) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h₁ : m ≤ A * r^(κ+δ+δ)) (h₂ : M^(n+1) * m ≤ B) :
    M*m ≤ (A+B)*r^δ*r^κ := by
  have h := hr.1
  by_cases he : M*r^δ ≤ 1
  · rw [Real.rpow_add h,Real.rpow_add h] at h₁
    have hh := mul_le_mul_of_nonneg_right he (show 0 ≤ A*r^δ*r^κ by positivity)
    linarith only [mul_le_mul_of_nonneg_left h₁ hx.le,hh,show 0 ≤ B*r^δ*r^κ by positivity]
  have hh : 1 ≤ M^n * r^(δ*(n:ℝ)) := by
    rw [Real.rpow_mul h.le,Real.rpow_natCast,← mul_pow]
    exact one_le_pow₀ (le_of_not_ge he)
  have hz : 1 ≤ M^n * r^(κ+δ) :=
    hh.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge h hr.2 hn)
      (pow_nonneg hx.le n))
  rw [Real.rpow_add h] at hz
  rw [pow_succ] at h₂
  linarith only [mul_le_mul_of_nonneg_right hz (mul_nonneg hx.le hm),
    mul_le_mul_of_nonneg_right h₂ (show 0 ≤ r^δ*r^κ by positivity),
    show 0 ≤ A*r^δ*r^κ by positivity]

theorem small_factor (hd : 0 < δ) (he : 0 < ε) (K : ℝ) :
    ∃ r₀, 0 < r₀ ∧ r₀ ≤ (1:ℝ) ∧ ∀ r ∈ Ioc 0 r₀, K*r^δ ≤ ε := by
  have h : Tendsto (fun r : ℝ => K*r^δ) (𝓝[>] 0) (𝓝 (K*(0:ℝ)^δ)) :=
    (continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr hd.le))).continuousWithinAt
  rw [Real.zero_rpow hd.ne',mul_zero] at h
  obtain ⟨s,hs,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h (gt_mem_nhds he))
  have hs' : 0 < s := hs
  refine ⟨min (s/2) 1,by positivity,min_le_right _ _,?_⟩
  intro r hr
  exact le_of_lt (hh (show r ∈ Ioo 0 s from
    ⟨hr.1,lt_of_le_of_lt (hr.2.trans (min_le_left _ _)) (half_lt_self hs)⟩))

end Fisher.Clipped
end FengWangKac.Boltzmann
