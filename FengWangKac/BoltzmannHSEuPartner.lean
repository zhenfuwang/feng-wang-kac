import FengWangKac.BoltzmannHSEuRemainder

/-! # The remaining principal partner, including the zeroth-order case -/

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
def partnerBudget (k : ℕ) (R W γ₀ K : ℝ) :=
  32*R*W*spinBudget γ₀ 1 K + 16*(2^k+1)*R^2*W^2*radialConstant γ₀

theorem Family.partner (H : Family n k₀ d R Z f) (hf : Fast f)
    (hγ : VerySoft γ) (hγ₀ : VerySoft γ₀) (he : γ₀ ≤ γ) (hb : b.Folded)
    (hd : Margin d) (hg : 18*d ≤ 3+γ₀) (hk : Deep d k₀) (hw : Window b d W)
    (hz : 1 ≤ Z) (hh : h ∈ Ioc (0:ℝ) 1) (hx : ‖ξ‖ ≤ h)
    (hi : 2*width d Z h ≤ π/2) (v : Velocity)
    (hxs : Fits xs 1) (hL : xs.length = n)
    (hp : PositiveDensity f) (ht : TranslationBound f K) (hK : 0 ≤ K)
    (hu : ∀ w, |f w| ≤ R) :
    2 * Decay.collision (full b γ) (Decay.translate ξ (directions xs f)) (inc ξ f) v ≤
      partnerBudget k₀ R W γ₀ K * levy b d Z h := by
  have hR := H.positive
  have hW := hw.positive
  have hY := radial_nonneg γ₀
  have hB := spinBudget_nonneg zero_le_one hK γ₀
  have hZ := zero_lt_one.trans_le hz
  have h₀ := hx.trans hh.2
  have hl := levy_nonneg b d hZ hh.1
  have hm := H.smooth hd hz hxs hL.le
  have hi' := (hf.dirs hxs).slide h₀
  have hj := hf.increment h₀
  unfold partnerBudget
  rcases Nat.eq_zero_or_pos n with hn|hn
  · have hex := List.length_eq_zero_iff.mp (hL.trans hn)
    subst xs
    obtain ⟨_,hf'⟩ := hi'.second
    obtain ⟨_,hg'⟩ := hj.second
    have hd' (w) : |f w| ≤ 2*R := (hu w).trans (by linarith)
    have hs := (H.top [] hxs hL).2.2 hh hx
    have ha := translation_collision hf' hg' hγ hγ₀ he hb hp hf.cont ht hK hd hg hz hw hh
      hi hx hs hd' hm v
    refine (le_abs_self _).trans (ha.trans ?_)
    exact mul_le_mul_of_nonneg_right (le_add_of_le_of_nonneg (by linarith)
      (by positivity)) hl
  have h₁ : Size 8 ((2^k₀+1)*R*h^(1-d)*h^(-(d^2))) (inc ξ f) :=
    H.lower_shift hd hk (fits_nil _) hn hh hx
  have h₂ := simple_error hi' hj hγ hγ₀ he hb hd hw (hm.shift ξ) h₁ v
  have h₃ : height d Z h * h^(-(d^2)) ≤ demand d Z h := by
    rw [demand,mul_assoc,mul_comm (height d Z h)]
    exact le_mul_of_one_le_left (mul_nonneg (Real.rpow_nonneg hh.1.le _)
      (height_pos hZ hh.1 d).le) (Real.one_le_rpow hz (by linarith [hd.pos]))
  refine h₂.trans ?_
  calc
    _ = 16*(2^k₀+1)*R^2*W*radialConstant γ₀*(height d Z h * h^(-(d^2))) :=
      by unfold height; ring
    _ ≤ 16*(2^k₀+1)*R^2*W*radialConstant γ₀*(W*levy b d Z h) :=
      mul_le_mul_of_nonneg_left (h₃.trans (hw.demand hz hh hi)) (by positivity)
    _ = 16*(2^k₀+1)*R^2*W^2*radialConstant γ₀*levy b d Z h := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hl


end Smoothing

end FengWangKac.Boltzmann.Continuation.Partial
