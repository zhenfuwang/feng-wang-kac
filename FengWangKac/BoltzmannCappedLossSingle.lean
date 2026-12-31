import FengWangKac.BoltzmannCappedLossCriterion
import FengWangKac.BoltzmannSuperlevelSpatial

/-! # From an isolated good scale to weighted lightness -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace CappedLoss
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {Z H : ℝ → ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}

open LocalMass LocalMass.Interior LocalMass.Kato
open MassTime (radius_pos radius_one twice)
variable {P₂ : ℕ → ℝ → ℝ} {W₂ : ℕ → ℝ}
open Partial Partial.Smoothing CapMass CriticalTrace

theorem single_light (hl : S.Limit φ u) (ht : 0 ≤ t)
    (hk : 0 < κ) (hm : κ < m)
    (n : ℕ) (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), CapMass.peak (u t) r ≤ r^m → Kato.Light (u t) r κ ε n := by
  let z := (m-κ)/(n+1)
  have hz : 0 < z := div_pos (sub_pos.mpr hm) (by positivity)
  have hz' : 0 < m-z*n-κ := by
    have he : z*((n:ℝ)+1) = m-κ := div_mul_cancel₀ _ (by positivity)
    nlinarith
  obtain ⟨j,hj⟩ := exists_nat_gt (κ/z)
  have hj' := (div_lt_iff₀ hz).mp hj
  have hj₀ : 0 < j := by exact_mod_cast (lt_trans (div_pos hk hz) hj)
  obtain ⟨M,hM,h₁⟩ := hl.moment (j+n) (by omega)
  have hd := hl.density t ht
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,small_cost hz' hε 1,
    small_cost (sub_pos.mpr hj') hε (3^(j+n)*M)] with r hr h₂ h₃
  intro h x
  rw [one_mul] at h₂
  have hr' := hr.1
  by_cases hx : 1+‖x‖ ≤ r^(-z)
  · refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hx n)
      ((sample_peak hd hr' x).trans h)
      (CapMass.cap_nonneg hd _ _) (by positivity)).trans ?_
    rw [← Real.rpow_mul_natCast hr'.le]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h₂ (Real.rpow_nonneg hr'.le κ))
    rw [← Real.rpow_add hr',← Real.rpow_add hr']
    congr 1
    ring
  have h₄ := position_cost hd hr' hr.2 (h₁ _ ht) x
  rw [pow_add (1+‖x‖),mul_assoc] at h₄
  have h₅ := (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.rpow_nonneg hr'.le _) (le_of_not_ge hx) j)
    (mul_nonneg (by positivity) (CapMass.cap_nonneg hd r x))).trans h₄
  rw [← Real.rpow_mul_natCast hr'.le,neg_mul,mul_comm z,Real.rpow_neg hr'.le,
    inv_mul_le_iff₀ (Real.rpow_pos_of_pos hr' _)] at h₅
  refine h₅.trans ((le_of_eq ?_).trans
    (mul_le_mul_of_nonneg_right h₃ (Real.rpow_nonneg hr'.le κ)))
  rw [mul_assoc,← Real.rpow_add hr',sub_add_cancel,mul_comm]

theorem dyadic_small (ha : 0 < a) (C : ℝ) :
    Tendsto (fun n : ℕ => (1+C*(n+1))*(MassTime.radius n)^a) atTop (𝓝 0) := by
  have hx : (1/2:ℝ)^a < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) ha
  have hy : 0 ≤ (1/2:ℝ)^a := by positivity
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 1 hy hx).const_mul C
  have hu := (tendsto_pow_atTop_nhds_zero_of_lt_one hy hx).const_mul (1+C)
  have hv := hu.add ht
  rw [mul_zero,mul_zero,add_zero] at hv
  refine hv.congr (fun n => ?_)
  change (1+C)*((1/2:ℝ)^a)^n+C*((n:ℝ)^1*((1/2:ℝ)^a)^n) = _
  rw [MassTime.radius,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/2),mul_comm (n:ℝ),Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2)]
  ring

end CappedLoss
end FengWangKac.Boltzmann.Continuation.Viscosity
