import FengWangKac.BoltzmannHSEsIterate

/-! # Recovering decay from moments and a Hölder modulus -/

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
def Increments (d Z : ℝ) (f : Velocity → ℝ) :=
  ∀ ⦃h ξ⦄, h ∈ Ioc (0:ℝ) 1 → ‖ξ‖ ≤ h → ∀ v, |inc ξ f v| ≤ height d Z h

theorem Increments.mod (hi : Increments d Z f) (hd : Margin d)
    (hs : ∀ w, |f w| ≤ M) (hM : 2*M ≤ K) (hZ : Z ≤ K) :
    Mod d K f := by
  refine mod_small hd hs (K := Z) (fun v ξ hx => ?_) hM hZ
  by_cases he : ξ = 0
  · simp only [he,inc,add_zero,sub_self,abs_zero,norm_zero,
      Real.zero_rpow hd.holder.1.ne',mul_zero,le_refl]
  exact hi ⟨norm_pos_iff.mpr he,hx⟩ le_rfl v

theorem tail_mul (k i : ℕ) (v : Velocity) : tail (i*k) v = (tail k v)^i := by
  rw [tail,tail,Nat.mul_comm,pow_mul,inv_pow]

theorem tail_scale (hd : Margin d) (k : ℕ) (v : Velocity) :
    ((tail k v)^2)^(1-d) ≤ tail k v := by
  have hp := tail_pos k v
  rw [← Real.rpow_two,← Real.rpow_mul hp.le]
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hp (tail_one k v)
    (show 1 ≤ 2*(1-d) by linarith [hd.upper])

theorem ball_moment (hf : PositiveDensity f) (hM : Expected volume (Relaxation.weight k₀ f) M)
    (v : Velocity) (hr : r ∈ Ioc (0:ℝ) 1) :
    (∫ w in closedBall v r, f w) ≤ 2^k₀ * tail k₀ v * M := by
  have ht := tail_pos k₀ v
  have h₀ := hM.scale (by positivity : 0 ≤ 2^k₀ * tail k₀ v)
  refine le_trans (setIntegral_mono_on hf.integrable.integrableOn
    h₀.integrable.integrableOn measurableSet_closedBall (fun w hw => ?_))
    ((setIntegral_le_integral h₀.integrable
      (ae_of_all _ (fun w => mul_nonneg (by positivity)
        (Relaxation.weight_nonneg hf _ _)))).trans h₀.le)
  rw [mem_closedBall,dist_eq_norm] at hw
  have hp := tail_local k₀ (hw.trans hr.2) v
  rw [add_sub_cancel] at hp
  have he : tail k₀ w * Relaxation.weight k₀ f w = f w := by
    rw [tail,Relaxation.weight,inv_mul_cancel_left₀ (pow_pos (bracket_pos w) _).ne']
  exact he.symm.trans_le (mul_le_mul_of_nonneg_right hp (Relaxation.weight_nonneg hf _ _))

theorem moment_size (hf : PositiveDensity f)
    (hM : Expected volume (Relaxation.weight (7*k₀) f) M) (hd : Margin d)
    (hi : Increments d Z f) (hz : 1 ≤ Z) :
    Size k₀ ((1 + 2^(7*k₀)*M/(π*4/3))*Z) f := by
  intro v
  have ht := tail_pos k₀ v
  have hh : (tail k₀ v)^2 ∈ Ioc (0:ℝ) 1 :=
    ⟨by positivity,pow_le_one₀ ht.le (tail_one _ _)⟩
  have h₀ := zero_lt_one.trans_le hz
  have hm := (integral_nonneg (Relaxation.weight_nonneg hf (7*k₀))).trans hM.le
  have hu (w) (hw : w ∈ closedBall v ((tail k₀ v)^2)) :
      f v - Z*tail k₀ v ≤ f w := by
    rw [mem_closedBall,dist_eq_norm] at hw
    have hs := (hi hh hw v).trans (mul_le_mul_of_nonneg_left (tail_scale hd _ _) h₀.le)
    rw [inc,add_sub_cancel] at hs
    linarith only [(abs_le.mp hs).1]
  have he := (setIntegral_mono_on (integrableOn_const (measure_closedBall_lt_top.ne))
    hf.integrable.integrableOn measurableSet_closedBall hu).trans (ball_moment hf hM v hh)
  rw [setIntegral_const,volume_velocity_ball v hh.1.le,smul_eq_mul,tail_mul] at he
  rw [abs_of_pos (hf.pos v)]
  apply le_trans _ (mul_le_mul_of_nonneg_right (show Z + 2^(7*k₀)*M/(π*4/3) ≤
    (1 + 2^(7*k₀)*M/(π*4/3))*Z from by
      rw [add_mul,one_mul]
      exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hz)) ht.le)
  apply le_of_mul_le_mul_left _ (show 0 < (π*4/3)*((tail k₀ v)^2)^3 by positivity)
  rw [add_mul,mul_add,← mul_assoc _ (2^(7*k₀)*M/(π*4/3)),
    show (π*4/3)*((tail k₀ v)^2)^3*(2^(7*k₀)*M/(π*4/3)) =
      ((tail k₀ v)^2)^3*(2^(7*k₀)*M) by field_simp]
  linarith only [he]


end Smoothing

end FengWangKac.Boltzmann.Continuation.Partial
