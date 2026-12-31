import FengWangKac.BoltzmannHSUeDamping

/-! # Excluding large higher differences at the time-weighted maximum -/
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

open Continuation

theorem Barrier.exclude (hB : Barrier b d M ν₀ l γ T c A B)
    (hf : Holder 8 α M (d+2) f) (ha : α ∈ Icc (0:ℝ) 1)
    (hh : Small h) (ht : t ∈ Ioc 0 T)
    (hw : Fits xs h) (hn : xs.length = d+2+2)
    (hd : Data f L K R) (hg : TwoGaussians f c C a A)
    (hm : ∀ w, branch xs f w ≤ branch xs f v)
    (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : B*h^(order (d+2) α)*h^(gain ν₀) < t*branch xs f v)
    (hv : 0 ≤ branch xs f v + t*branch xs (Decay.collision (full b γ) f f) v) : False := by
  have h₀ := hh.1.1
  have ht₀ := ht.1
  have ht₁ := ht₀.trans_le ht.2
  have hR := radius_pos v
  have hS := sweep_pos
  have hK := budget_nonneg 8 (d+2) hf.nonneg
  have hE := expense_nonneg hb.folded d M ν₀ γ
  have hH := hf.high ha hh.1 hw (by omega) hn.le
  have h₁ := hB.radial h₀ ht hf.nonneg hu ((le_abs_self _).trans (hH v))
  have h₂ := hB.lower hb hh ht hg.lower_pos hf.nonneg hu
  have h₃ := hf.collision ha hh hw hn hd hg hm hγ hb
  have h₄ : branch xs f v ≤ budget 8 (d+2) M*h^(target d α ν₀) :=
    ((le_abs_self _).trans (hH.bound v)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hh.1.1 hh.1.2
        (by unfold target; linarith [hb.exponent.1])) hK)
  have he : 2*branch xs f v + t*(expense b d M ν₀ γ*h^(target d α ν₀)) ≤
      (2*budget 8 (d+2) M + T*expense b d M ν₀ γ)*h^(target d α ν₀) := by
    linarith only [h₄,mul_le_mul_of_nonneg_right ht.2
      (by positivity : 0 ≤ expense b d M ν₀ γ*h^(target d α ν₀))]
  have h₅ := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ sweep*radius v^4*h^(gain ν₀))
  have h₆ := mul_le_mul_of_nonneg_right h₁
    (by positivity : 0 ≤ sweep*((2*budget 8 (d+2) M + T*expense b d M ν₀ γ)*h^(target d α ν₀)))
  have h₇ := mul_lt_mul_of_pos_right hB.strict (Real.rpow_pos_of_pos h₀ (target d α ν₀))
  have h₈ := mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ t*h^(gain ν₀))
  have h₉ := mul_nonneg (by positivity : 0 ≤ sweep*radius v^4*h^(gain ν₀)) hv
  linarith only [h₂,h₅,h₆,h₇,h₈,h₉]

end Appendix.ClassicalUpgrade.HigherOrder
end FengWangKac.Boltzmann
