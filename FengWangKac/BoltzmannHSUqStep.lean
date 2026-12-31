import FengWangKac.BoltzmannHSUqDistance

/-! # Interpolation of finite differences by subdividing a step -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Partial.Smoothing
open Appendix Appendix.ClassicalUpgrade Appendix.ClassicalUpgrade.HigherOrder
open Appendix.ClassicalUpgrade.HigherOrder.Spacetime
open Viscosity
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

variable {u' w₁ w₂ : ℝ → Velocity → ℝ} {f₁ f₂ g₁ g₂ : Velocity → ℝ}
variable {L₁ L₂ M₁ M₂ : ℝ} {I : Set ℝ}
variable {φ : ℕ → ℕ} {S : Viscosity.Scheme b γ f}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
theorem step_count (hr : 0 < r) (hr' : r ≤ 1/2) (hx : ‖x‖ ≤ 1) (hx' : 0 < ‖x‖) :
    ∃ n : ℕ, 0 < (n:ℝ) ∧ r ≤ n*‖x‖ ∧ n*‖x‖ ≤ 1 ∧
      ∀ i : ℕ, i < n → (i:ℝ)*‖x‖ ≤ r := by
  let n := ⌈r/‖x‖⌉₊
  have hl : r ≤ n*‖x‖ := (div_le_iff₀ hx').mp (Nat.le_ceil _)
  have hn : 0 < (n:ℝ) := (div_pos hr hx').trans_le (Nat.le_ceil _)
  have hh : (n:ℝ)*‖x‖ < r+‖x‖ := by
    have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_pos hr hx').le) hx'
    rwa [add_mul,one_mul,div_mul_cancel₀ _ hx'.ne'] at h
  refine ⟨n,hn,hl,?_,fun i hi => ?_⟩
  · rcases le_total ‖x‖ r with he|he
    · linarith only [he,hh,hr']
    have hs : n ≤ 1 := Nat.ceil_le.mpr (by rw [Nat.cast_one]; exact (div_le_one hx').mpr he)
    exact (mul_le_of_le_one_left hx'.le (by exact_mod_cast hs)).trans hx
  have hi' : (i:ℝ)+1 ≤ n := by exact_mod_cast (show i+1 ≤ n from hi)
  linarith only [hh,mul_le_mul_of_nonneg_right hi' hx'.le]

theorem progression (h : ∀ i : ℕ, i < n → |inc ((i:ℝ) • x) (inc x f) v| ≤ M) :
    |(n:ℝ)*inc x f v - inc ((n:ℝ) • x) f v| ≤ (n:ℝ)*M := by
  induction n with
  | zero => simp [inc]
  | succ n ih =>
    have hh := (abs_sub _ _).trans (add_le_add
      (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n n.lt_succ_self))
    rw [Nat.cast_succ,add_mul (n:ℝ) 1 M,one_mul]
    refine le_trans (le_of_eq (congrArg abs ?_)) hh
    rw [add_smul,one_smul]
    simp only [inc,← add_assoc]
    ring

theorem interpolate_first (hr : 0 < r) (hr' : r ≤ 1/2)
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) (he : 2*δ ≤ r*(ε-M*r))
    (h : ∀ y, |f y| ≤ δ)
    (hd : ∀ y, ‖y‖ ≤ 1 → |inc y (inc x f) v| ≤ M*‖y‖*‖x‖)
    (hx : ‖x‖ ≤ 1) : |inc x f v| ≤ ε*‖x‖ := by
  rcases eq_or_ne x 0 with rfl|hx'
  · simp [inc]
  obtain ⟨n,hn,h₀,_,hi⟩ := step_count hr hr' hx (norm_pos_iff.mpr hx')
  have hh (i : ℕ) (hit : i < n) : |inc ((i:ℝ) • x) (inc x f) v| ≤ M*r*‖x‖ := by
    have hj : ‖(i:ℝ) • x‖ ≤ r := by
      rw [norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg i)]
      exact hi i hit
    exact (hd _ (hj.trans (by linarith))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj hM) (norm_nonneg _))
  have hb := progression hh
  have hc : |inc ((n:ℝ) • x) f v| ≤ 2*δ :=
    (abs_sub _ _).trans ((add_le_add (h _) (h _)).trans_eq (two_mul _).symm)
  have hs := abs_sub_le ((n:ℝ)*inc x f v) (inc ((n:ℝ) • x) f v) 0
  rw [sub_zero,sub_zero,abs_mul,abs_of_pos hn] at hs
  have hz : 0 ≤ ε-M*r := nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ 2*δ).trans he) hr
  exact le_of_mul_le_mul_left (by
    linarith only [hs,hb,hc,he,mul_le_mul_of_nonneg_right h₀ hz]) hn

end Continuation.Partial.Smoothing
end FengWangKac.Boltzmann
