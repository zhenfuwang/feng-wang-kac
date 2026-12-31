import FengWangKac.BoltzmannHSUfTransfer

/-! # Trading a small fraction of the Hölder exponent for polynomial decay -/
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

theorem Size.mono (hf : Size k M f) (hk : j ≤ k) (hM : M ≤ B) :
    Size j B f := by
  intro v
  have hm := ((abs_nonneg _).trans (hf.bound v)).trans hM
  exact (hf v).trans (mul_le_mul hM (tail_anti hk v) (tail_pos _ _).le hm)

theorem Size.inc (hf : Size k M f) (hx : ‖x‖ ≤ 1) (v : Velocity) :
    |Decay.inc x f v| ≤ (2^k+1)*M*tail k v := by
  have hm := (abs_nonneg _).trans (hf.bound v)
  exact (abs_sub _ _).trans ((add_le_add ((hf (v+x)).trans
    (mul_le_mul_of_nonneg_left (tail_local k hx v) hm)) (hf v)).trans_eq (by ring))

theorem tail_prod (k j : ℕ) (v : Velocity) : tail (k+j) v = tail k v * tail j v := by
  unfold tail
  rw [pow_add,mul_inv_rev,mul_comm]

theorem tail_power (k n : ℕ) (v : Velocity) : tail (k*n) v = tail k v ^ n := by
  unfold tail
  rw [pow_mul,inv_pow]

theorem Size.interpolate (hf : Size (k*n+k) M f)
    (hi : Shift 0 σ B f) (hB : 0 ≤ B) (hn : α ≤ (σ-α)*n) :
    Shift k α (B + (2^(k*n+k)+1)*M) f := by
  intro h x hh hx v
  have hm := (abs_nonneg _).trans (hf.bound v)
  have hp := hh.1
  have ht := tail_pos k v
  rcases le_total (h^(σ-α)) (tail k v) with he|he
  · have hu := (hi hh hx v).trans (mul_le_of_le_one_right (by positivity) (tail_one _ _))
    rw [show h^σ = h^α*h^(σ-α) by rw [← Real.rpow_add hp]; congr 1; ring,← mul_assoc] at hu
    exact hu.trans (mul_le_mul
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
      he (by positivity) (by positivity))
  have hu := hf.inc (hx.trans hh.2) v
  rw [tail_prod,tail_power] at hu
  have he' : tail k v ^ n ≤ h^α := by
    refine (pow_le_pow_left₀ ht.le he _).trans ?_
    rw [← Real.rpow_mul_natCast hp.le]
    exact Real.rpow_le_rpow_of_exponent_ge hp hh.2 hn
  rw [← mul_assoc] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right (mul_le_mul
    (le_add_of_nonneg_left hB) he' (by positivity) (by positivity)) ht.le)

theorem shift_unweighted (hh : ∀ ⦃h x⦄, h ∈ Ioc (0:ℝ) 1 → ‖x‖ ≤ h →
    ∀ v, |inc x f v| ≤ M*h^α) : Shift 0 α M f := by
  intro h x hi hx v
  simpa only [tail,pow_zero,inv_one,mul_one] using hh hi hx v

theorem interpolation_index (h : α < σ) :
    ∃ n : ℕ, α ≤ (σ-α)*n := by
  obtain ⟨n,hn⟩ := exists_nat_gt (α/(σ-α))
  exact ⟨n,(div_lt_iff₀ (sub_pos.mpr h)).mp hn |>.le.trans_eq (mul_comm _ _)⟩

end Appendix.ClassicalUpgrade.HigherOrder
end FengWangKac.Boltzmann
