import FengWangKac.BoltzmannSuperlevelTrace
import FengWangKac.BoltzmannHSEccAll
import FengWangKac.BoltzmannHSLnLate
import FengWangKac.BoltzmannGaussianMixture

/-! # Stability of mass bounds above one radius under small L¹ perturbations -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace TailRegularity
open LocalMass LocalMass.Interior LocalMass.Interior.Bootstrap
open LocalMass.Interior.Bootstrap.Flow
open Appendix.ClassicalUpgrade hiding sample
open CapMass
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y : ℝ}
variable {k : ℕ} {j κ c₀ : ℝ} {H N Z G E P Q p q θ ξ α₀ β₀ δ₀ : ℝ}
variable {h y z x₁ v₁ w₁ : Velocity} {J J' : Spin} {ψ χ : Velocity → ℝ}
variable {F : Spin × Velocity → ℝ} {U : Velocity → ℝ} {A₀ : Spin → ℝ}
variable {e e' σ : Direction} {L₀ V W : Frame} {H₀ : Velocity → ℝ}
open Partial Partial.Smoothing

theorem above (hf : Density f) (hg : Density g)
    (h : Growth g 0 K m) (hm : 0 < m) (ha : 0 < a) (he : velocityL1 f g ≤ a^m) :
    Growth f a (K+1) m := by
  intro r hr hr' hu
  refine peak_le fun x => ?_
  have h₁ := (abs_le.mp (sample_dist (probe_cap hr) hf.integrable hg.integrable x)).2
  have h₂ := (sample_peak hg hr x).trans (h r hr hr.le hu)
  linarith only [h₁,h₂,he,Real.rpow_le_rpow ha.le hr' hm.le]

theorem light (hl : S.Limit φ u) (hk : 0 < κ) (hm : κ < m)
    (K : ℝ) (n : ℕ) (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ t ≥ 0, Growth (u t) r K m → Kato.Light (u t) r κ ε n := by
  let z := (m-κ)/(n+1)
  have hz : 0 < z := div_pos (sub_pos.mpr hm) (by positivity)
  have hz' : 0 < m-z*n-κ := by
    have he : z*((n:ℝ)+1) = m-κ := div_mul_cancel₀ _ (by positivity)
    nlinarith
  obtain ⟨j,hj⟩ := exists_nat_gt (κ/z)
  have hj' := (div_lt_iff₀ hz).mp hj
  have hj₀ : 0 < j := by exact_mod_cast (lt_trans (div_pos hk hz) hj)
  obtain ⟨M,hM,h₁⟩ := hl.moment (j+n) (by omega)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,small_cost hz' hε K,
    small_cost (sub_pos.mpr hj') hε (3^(j+n)*M)] with r hr h₂ h₃
  intro t ht h x
  have hd := hl.density t ht
  have hr' := hr.1
  by_cases hx : 1+‖x‖ ≤ r^(-z)
  · refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hx n)
      ((sample_peak hd hr' x).trans (h _ hr' le_rfl hr.2))
      (CapMass.cap_nonneg hd _ _) (by positivity)).trans ?_
    rw [← Real.rpow_mul_natCast hr'.le]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h₂ (Real.rpow_nonneg hr'.le κ))
    rw [mul_left_comm,← Real.rpow_add hr',mul_assoc,← Real.rpow_add hr']
    congr 2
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

end TailRegularity
end FengWangKac.Boltzmann.Continuation.Viscosity
