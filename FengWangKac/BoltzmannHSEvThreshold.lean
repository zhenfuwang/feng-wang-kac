import FengWangKac.BoltzmannHSEvWinner

/-! # Contact heights and the time-dependent barrier -/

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
theorem score_le (ht : a < t) (hd : Margin d) (hh : 0 < h) :
    score u a d xs t v h ξ ≤ clock a t d * Z ↔
      inc ξ (directions xs (u t)) v ≤ height d Z h := by
  have hp : 0 < h^(1-d) := by positivity
  rw [score,div_le_iff₀ hp,mul_assoc]
  exact mul_le_mul_iff_right₀ (clock_pos hd ht)

theorem Upper.at_time (hu : Upper u n a T d B) (hd : Margin d)
    (ht : t ∈ Ioc a T) (hb : B ≤ clock a t d * Z) :
    Highest n d Z (u t) := by
  intro xs hw hl h ξ hh hx v
  have hi := hu xs t v h ξ ⟨hw,hl,Ioc_subset_Icc_self ht,hh,hx⟩
  have hj := hu xs t (v+ξ) h (-ξ) ⟨hw,hl,Ioc_subset_Icc_self ht,hh,by simpa using hx⟩
  have h₁ := (score_le ht.1 hd hh.1).mp (hi.trans hb)
  have h₂ := (score_le ht.1 hd hh.1).mp (hj.trans hb)
  rw [inc,add_neg_cancel_right] at h₂
  rw [inc] at h₁ ⊢
  exact abs_le.mpr ⟨by linarith only [h₂],h₁⟩

theorem clock_cancel (hd : Margin d) (ht : a < t) :
    (clock a t d)^d = t-a := by
  rw [clock,← Real.rpow_mul (sub_pos.mpr ht).le,inv_mul_cancel₀ hd.pos.ne',Real.rpow_one]

theorem threshold_exists (hd : Margin d) (ha : a < T) (U : ℝ) :
    ∃ B > (0:ℝ), ∀ t ∈ Ioc a T, ∀ Z > (0:ℝ), B < clock a t d * Z →
      1 ≤ Z ∧ U ≤ Z^d ∧ d⁻¹ < (t-a)*Z^d := by
  let L := max 1 |U|
  have hL : 1 ≤ L := le_max_left _ _
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have ht := sub_pos.mpr ha
  have h₀ := hd.pos
  let D := max (L*(T-a)) d⁻¹
  have hD : 0 < D := lt_of_lt_of_le (inv_pos.mpr h₀) (le_max_right _ _)
  refine ⟨D^d⁻¹,by positivity,fun t ht' Z hZ hb => ?_⟩
  have hp := clock_pos hd ht'.1
  have hi := Real.rpow_lt_rpow (by positivity) hb h₀
  rw [← Real.rpow_mul hD.le,inv_mul_cancel₀ h₀.ne',Real.rpow_one,
    Real.mul_rpow hp.le hZ.le,clock_cancel hd ht'.1] at hi
  have hj := (mul_le_mul_of_nonneg_left (sub_le_sub_right ht'.2 a) hL'.le).trans
    (le_max_left (L*(T-a)) d⁻¹)
  have hl : L < Z^d := lt_of_mul_lt_mul_right ((hj.trans_lt hi).trans_eq (mul_comm _ _))
    (sub_pos.mpr ht'.1).le
  refine ⟨?_,((le_abs_self U).trans (le_max_right _ _)).trans hl.le,
    (le_max_right _ _).trans_lt hi⟩
  by_contra! hz
  exact not_lt.mpr (Real.rpow_le_one hZ.le hz.le hd.pos.le) (hL.trans_lt hl)

theorem extract (hd : Margin d) (ht : Testable n a T xs t v h ξ)
    (hp : 0 < score u a d xs t v h ξ)
    (hu : Upper u n a T d (score u a d xs t v h ξ)) :
    t ∈ Ioc a T ∧ ∃ Z > (0:ℝ), score u a d xs t v h ξ = clock a t d * Z ∧
      Highest n d Z (u t) ∧ Peak d Z h ξ v (directions xs (u t)) := by
  obtain ⟨hw,hl,ht',hh,hx⟩ := ht
  have ha : a < t := by
    rcases ht'.1.eq_or_lt with he|he
    · subst t
      simp only [score,sub_self,Real.zero_rpow (inv_pos.mpr hd.pos).ne',zero_mul,
        zero_div,lt_self_iff_false] at hp
    exact he
  have hp' := clock_pos hd ha
  let Z := score u a d xs t v h ξ / clock a t d
  have he : score u a d xs t v h ξ = clock a t d * Z := (mul_div_cancel₀ _ hp'.ne').symm
  have h₁ := hu.at_time hd ⟨ha,ht'.2⟩ he.le
  refine ⟨⟨ha,ht'.2⟩,Z,div_pos hp hp',he,h₁,peak (h₁ xs hw hl) hh hx ?_⟩
  have h₂ := (Real.rpow_pos_of_pos hh.1 (1-d))
  rw [score,div_eq_iff h₂.ne',mul_assoc] at he
  exact mul_left_cancel₀ hp'.ne' he


end Smoothing

end FengWangKac.Boltzmann.Continuation.Partial
