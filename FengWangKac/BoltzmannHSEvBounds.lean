import FengWangKac.BoltzmannHSEvJoint

/-! # Compactness bounds for a positive weighted slope -/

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
variable {I : Set ℝ} {t t₀ : ℝ} {u' : ℝ → Velocity → ℝ}
theorem shape_dirs (hs : Shape k₀ (xs.length+n+1) M f) (hw : Fits xs 1) :
    Shape k₀ (n+1) M (directions xs f) := by
  induction xs generalizing f with
  | nil => simpa only [List.length_nil,zero_add,directions] using hs
  | cons y ys ih =>
    rw [List.length_cons,show ys.length+1+n+1 = ys.length+n+2 by omega] at hs
    exact ih (hs.component (fits_cons.mp hw).1) (fits_cons.mp hw).2

def clock (a t d : ℝ) := (t-a)^d⁻¹

theorem clock_nonneg (_hd : Margin d) (ht : a ≤ t) : 0 ≤ clock a t d :=
  Real.rpow_nonneg (sub_nonneg.mpr ht) _

theorem clock_pos (_hd : Margin d) (ht : a < t) : 0 < clock a t d :=
  Real.rpow_pos_of_pos (sub_pos.mpr ht) _

theorem clock_mono (hd : Margin d) (ht : a ≤ t) (hT : t ≤ T) :
    clock a t d ≤ clock a T d :=
  Real.rpow_le_rpow (sub_nonneg.mpr ht) (sub_le_sub_right hT _) (inv_pos.mpr hd.pos).le

theorem slope_decay (hu : Stable (Icc a T) u) (hd : Margin d) (n : ℕ) :
    ∃ K > (0:ℝ), ∀ xs, Fits xs 1 → xs.length = n → ∀ t ∈ Icc a T, ∀ v,
      ∀ h ∈ Ioc (0:ℝ) 1, ∀ ξ, ‖ξ‖ ≤ h →
        score u a d xs t v h ξ ≤ K*tail 1 v*h^d := by
  obtain ⟨M,hM,hm⟩ := hu.estimates 1 (n+1)
  refine ⟨1+|clock a T d| * M,by positivity,fun xs hw hn t ht v h hh ξ hx => ?_⟩
  subst n
  have hi := (shape_dirs (n := 0) (by simpa using hm t ht) hw).first (hx.trans hh.2) v
  have hp := hh.1
  have h₁ := le_abs_self (inc ξ (directions xs (u t)) v)
  have h₂ := (clock_mono hd ht.1 ht.2).trans (le_abs_self _)
  have h₃ := clock_nonneg hd ht.1
  have hv := tail_pos 1 v
  refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (h₁.trans hi) h₃) (by positivity : 0 ≤ h^(1-d))) ?_
  calc
    _ ≤ |clock a T d| * (M*h*tail 1 v) / h^(1-d) := by gcongr; exact h₂
    _ = (|clock a T d| * M)*tail 1 v*h^d := by
      rw [Real.rpow_sub hp,Real.rpow_one]
      have hs : 0 < h^d := by positivity
      field_simp
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_left zero_le_one

theorem confine (hd : Margin d) (hK : 0 < K) (hB : 0 < B)
    (hh : h ∈ Ioc (0:ℝ) 1) (he : B ≤ K * tail 1 v * h^d) :
    ‖v‖ ≤ K/B ∧ (B/K)^d⁻¹ ≤ h := by
  have hv := bracket_pos v
  have hp := hh.1
  constructor
  · have hi := he.trans (mul_le_of_le_one_right (mul_nonneg hK.le (tail_pos _ _).le)
      (Real.rpow_le_one hp.le hh.2 hd.pos.le))
    rw [tail,pow_one,← div_eq_mul_inv,le_div_iff₀ hv,mul_comm] at hi
    exact (norm_le_bracket v).trans ((le_div_iff₀ hB).mpr hi)
  have hi := he.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hK.le (tail_one _ _)) (Real.rpow_nonneg hp.le _))
  rw [mul_comm,← div_le_iff₀ hK] at hi
  have he' := Real.rpow_le_rpow (by positivity) hi (inv_pos.mpr hd.pos).le
  rw [← Real.rpow_mul hp.le,mul_inv_cancel₀ hd.pos.ne',Real.rpow_one] at he'
  exact he'


end Smoothing

end FengWangKac.Boltzmann.Continuation.Partial
