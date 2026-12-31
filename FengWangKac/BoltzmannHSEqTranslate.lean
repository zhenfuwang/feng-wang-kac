import FengWangKac.BoltzmannHSEqRadial

/-! # A power saving for partner translations -/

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
def height (d Z h : ℝ) := Z*h^(1-d)

theorem height_pos (hZ : 0 < Z) (hh : 0 < h) (d : ℝ) : 0 < height d Z h :=
  mul_pos hZ (Real.rpow_pos_of_pos hh _)

theorem height_lower (hd : Margin d) (hZ : 1 ≤ Z) (hh : h ∈ Ioc (0:ℝ) 1) :
    h ≤ height d Z h * Z⁻¹ := by
  have hz := zero_lt_one.trans_le hZ
  rw [height,mul_right_comm,mul_inv_cancel₀ hz.ne',one_mul]
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2
    (show 1-d ≤ 1 by linarith [hd.pos])

theorem translation_estimate (hf : PositiveDensity f) (ht : TranslationBound f K)
    (hk : 0 ≤ K) (hd : Margin d) (hZ : 1 ≤ Z)
    (hh : h ∈ Ioc (0:ℝ) 1) (hx : ‖ξ‖ ≤ h) :
    Expected volume (fun w => |inc ξ f w|) ((K*height d Z h)*(Z^(-(1/3:ℝ)))^3) := by
  have hz := zero_lt_one.trans_le hZ
  have he : (Z^(-(1/3:ℝ)))^3 = Z⁻¹ := by
    rw [← Real.rpow_mul_natCast hz.le]
    norm_num
    rw [Real.rpow_neg hz.le,Real.rpow_one]
  have hi := ht (-ξ)
  simp only [sub_neg_eq_add,norm_neg] at hi
  refine ⟨((hf.integrable.comp_add_right ξ).sub hf.integrable).abs,hi.trans ?_⟩
  rw [he,mul_assoc,mul_comm ‖ξ‖]
  exact mul_le_mul_of_nonneg_left (hx.trans (height_lower hd hZ hh)) hk

theorem spin_translation (hγ : VerySoft γ) (hγ₀ : VerySoft γ₀) (he : γ₀ ≤ γ)
    (hf : PositiveDensity f) (hc : Continuous f) (ht : TranslationBound f K) (hk : 0 ≤ K)
    (hd : Margin d) (hg : 18*d ≤ 3+γ₀) (hZ : 1 ≤ Z)
    (hh : h ∈ Ioc (0:ℝ) 1) (hx : ‖ξ‖ ≤ h) (hm : ∀ w, |inc ξ f w| ≤ height d Z h)
    (v : Velocity) :
    Expected (spinLaw γ) (fun X => spinWeight X * |inc ξ f (partner v X)|)
      (spinBudget γ₀ 1 K * height d Z h * Z^(-6*d)) := by
  have hz := zero_lt_one.trans_le hZ
  have hr : Z^(-(1/3:ℝ)) ∈ Ioc (0:ℝ) 1 :=
    ⟨by positivity,Real.rpow_le_one_of_one_le_of_nonpos hZ (by norm_num)⟩
  have hi := translation_estimate hf ht hk hd hZ hh hx
  refine (spin_estimate hγ hγ₀ he hr (inc_cont hc ξ).abs.measurable (fun _ => abs_nonneg _)
    hm hi v).trans ?_
  rw [← Real.rpow_mul hz.le]
  have hc' := spinBudget_nonneg zero_le_one hk γ₀
  have h' := height_pos hz hh.1 d
  exact mul_le_mul (le_of_eq (by unfold spinBudget; ring))
    (Real.rpow_le_rpow_of_exponent_le hZ (by linarith)) (by positivity)
    (by positivity)

theorem spin_tail (hγ : VerySoft γ) (hγ₀ : VerySoft γ₀) (he : γ₀ ≤ γ) (v : Velocity) :
    Expected (spinLaw γ) (fun X => spinWeight X * tail 8 (partner v X))
      (spinBudget γ₀ 1 polynomialMass) := by
  exact spin_base hγ hγ₀ he (tail_continuous 8).measurable
    (fun _ => (tail_pos _ _).le) (tail_one 8) ⟨tail_int (by decide),le_rfl⟩ v


end Smoothing

end FengWangKac.Boltzmann.Continuation.Partial
