import FengWangKac.BoltzmannHSUeRadial

/-! # Arbitrary-order estimate for the non-cutoff collision operator -/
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

theorem weight_integrable (hb : PowerAngles b β ν₀ (π/2) l D) :
    Integrable (weight ν₀) (angleMeasure b) := by
  have hi : Integrable (fun s => s^2) (angleMeasure b) := by
    simpa only [Real.rpow_two] using hb.moment hb.exponent.2
  exact hi.add (hb.moment (exponent_range hb.exponent).1)

def expense (b : Angular) (d : ℕ) (M ν₀ γ : ℝ) :=
  errorConstant d M * Third.price γ * (∫ s, weight ν₀ s ∂angleMeasure b)

theorem expense_nonneg (hb : b.Folded) (d : ℕ) (M ν₀ γ : ℝ) : 0 ≤ expense b d M ν₀ γ :=
  mul_nonneg (mul_nonneg (errorConstant_nonneg _ _) (Third.price_nonneg _))
    (integral_nonneg_of_ae ((angleMeasure_range hb).mono fun _ hs => (weight_pos hs _).le))

open Continuation in
theorem Holder.collision (hf : Holder 8 α M (d+2) f)
    (ha : α ∈ Icc (0:ℝ) 1) (hh : Small h)
    (hw : Fits xs h) (hn : xs.length = d+2+2)
    (hd : Data f L K R) (ht : TwoGaussians f c C a A)
    (hm : ∀ w, branch xs f w ≤ branch xs f v)
    (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ (π/2) l D) :
    sweep*radius v^4 * (2 * branch xs (Decay.collision (full b γ) f f) v) ≤
      sweep*radius v^4*(expense b d M ν₀ γ*h^(target d α ν₀)) -
      (angleMeasure b).real (band (window h))*debit d α M c A h (window h) (branch xs f v) := by
  cases xs with
  | nil => simp at hn
  | cons x xs =>
    have hi := through (through_angle hd.second hγ hb.folded) (x::xs)
    have hp := hh.1.1
    have hw₀ : 0 < window h := Real.rpow_pos_of_pos hp _
    have ht₁ := (band_measure hb hw₀ hh.2.2).1
    have hh' := (integrableOn_const (C := debit d α M c A h (window h)
      (branch (x::xs) f v)) ht₁).integrable_indicator
      (show MeasurableSet (band (window h)) from measurableSet_Ioc)
    have hu := (weight_integrable hb).const_mul
      (sweep*radius v^4*(errorConstant d M*h^(target d α ν₀)*Third.price γ))
    have hx := integral_mono_ae ((hi.int v).const_mul (sweep*radius v^4*2)) (hu.sub' hh')
      ((angleMeasure_range hb.folded).mono fun _ hs =>
        hf.angle ha hh.1 hw hn hd.background ht hm hγ hs hb.exponent hh.2.1)
    rw [integral_const_mul,integral_sub hu hh',integral_const_mul,
      integral_indicator (show MeasurableSet (band (window h)) from measurableSet_Ioc),
      setIntegral_const,smul_eq_mul] at hx
    rw [hi.eq,← mul_assoc]
    exact hx.trans_eq (by unfold expense; ring)

end Appendix.ClassicalUpgrade.HigherOrder
end FengWangKac.Boltzmann
