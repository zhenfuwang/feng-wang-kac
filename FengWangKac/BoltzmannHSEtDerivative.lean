import FengWangKac.BoltzmannHSEtTail

/-! # Interpolation with the preceding directional derivative -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
open Fisher.LocalCap

open Appendix.Regularized Decay
variable {c₀ A₀ Λ : ℝ}
open Viscosity Appendix.ClassicalUpgrade
open Appendix.ClassicalUpgrade.HigherOrder
namespace Smoothing

variable {ν₁ μ α₀ Λ₀ W H : ℝ} {β₁ : ℝ → ℝ}
variable {ξ ξ' y₀ y₁ y₂ : Velocity} {J : Spin}
open Appendix.ClassicalUpgrade.HigherOrder.Spacetime
variable {xs ys zs : List Velocity} {i j' n' : ℕ}
variable {g₁ g₂ : Velocity → ℝ} {i' k₀ k₁ n₀ n₁ : ℕ}
variable {k₂ k₃ : ℕ}
theorem derivative_step (hf : ContDiff ℝ 1 f) (hi : Increments d Z (along ξ f))
    (hx : ‖ξ‖ ≤ 1) (hp : p ∈ Ioc (0:ℝ) 1) (v : Velocity) :
    |along ξ f v| ≤ |inc (p • ξ) f v| / p + height d Z p := by
  obtain ⟨t,ht,he⟩ := diff_mean hf ξ hp.1 v
  have hh := hi hp ((displacement hx ht.1.le).trans ht.2.le) v
  have hd : |along ξ f (v+t • ξ)| = |inc (p • ξ) f v| / p := by
    rw [along,← he,ClassicalUpgrade.diff,abs_div,abs_of_pos hp.1,inc]
  rw [inc,abs_sub_comm] at hh
  linarith only [hd,hh,abs_sub_abs_le_abs_sub (along ξ f v) (along ξ f (v+t • ξ))]

theorem derivative_uniform (hf : ContDiff ℝ 1 f) (hm : Mod d M f)
    (hi : Increments d Z (along ξ f)) (hx : ‖ξ‖ ≤ 1)
    (hd : Margin d) (hz : 1 ≤ Z) (v : Velocity) :
    |along ξ f v| ≤ (M+1)*Z^d := by
  have hZ := zero_lt_one.trans_le hz
  have he : Z⁻¹ ∈ Ioc (0:ℝ) 1 := ⟨inv_pos.mpr hZ,inv_le_one_of_one_le₀ hz⟩
  have h₁ := (hm.step v (Z⁻¹ • ξ)).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) (displacement hx he.1.le) hd.holder.1.le) hm.nonneg)
  refine (derivative_step hf hi hx he v).trans ((add_le_add
    (div_le_div_of_nonneg_right h₁ he.1.le) le_rfl).trans_eq ?_)
  rw [height,Real.inv_rpow hZ.le,Real.rpow_sub hZ,Real.rpow_one]
  have h₂ : 0 < Z^d := by positivity
  field_simp

theorem derivative_tail (hf : ContDiff ℝ 1 f) (hm : Size (7*k₀) M f)
    (hi : Increments d Z (along ξ f)) (hx : ‖ξ‖ ≤ 1)
    (hd : Margin d) (hz : 1 ≤ Z) :
    Size k₀ (((2^(7*k₀)+1)*M + 1)*Z) (along ξ f) := by
  intro v
  have hZ := zero_lt_one.trans_le hz
  have hM := (abs_nonneg _).trans (hm.bound 0)
  have hp := tail_pos k₀ v
  have h₀ : (tail k₀ v)^2 ∈ Ioc (0:ℝ) 1 :=
    ⟨by positivity,pow_le_one₀ hp.le (tail_one _ _)⟩
  have h₁ (x : Velocity) (hx' : ‖x‖ ≤ 1) :
      |inc x f v| ≤ (2^(7*k₀)+1)*M*(tail k₀ v)^7 := by
    have ht := (hm (v+x)).trans (mul_le_mul_of_nonneg_left (tail_local _ hx' _) hM)
    have hu := (abs_sub _ _).trans (add_le_add ht (hm v))
    rw [tail_mul] at hu
    exact hu.trans_eq (by ring)
  have h₂ := h₁ _ ((displacement hx h₀.1.le).trans h₀.2)
  have h₃ : (2^(7*k₀)+1)*M*(tail k₀ v)^7/((tail k₀ v)^2) ≤
      (2^(7*k₀)+1)*M*Z*tail k₀ v := by
    rw [div_le_iff₀ h₀.1,mul_assoc _ (tail k₀ v)]
    refine (mul_le_mul_of_nonneg_left
      (show (tail k₀ v)^7 ≤ Z*(tail k₀ v*(tail k₀ v)^2) from ?_) (by positivity)).trans_eq
      (by ring)
    exact (pow_le_pow_of_le_one hp.le (tail_one _ _) (show 3 ≤ 7 by decide)).trans
      ((le_mul_of_one_le_left (by positivity) hz).trans_eq (by ring))
  refine (derivative_step hf hi hx h₀ v).trans ?_
  exact (add_le_add ((div_le_div_of_nonneg_right h₂ h₀.1.le).trans h₃)
    (mul_le_mul_of_nonneg_left (tail_scale hd _ _) hZ.le)).trans_eq (by ring)


end Smoothing

end FengWangKac.Boltzmann.Continuation.Partial
