import FengWangKac.BoltzmannHSUakShift

/-! # Critical partner estimates for first derivatives and mass -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace

namespace FengWangKac.Boltzmann.Continuation.Viscosity.FluxSpace
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {I α Q₀ q p x y z F G r₀ : ℝ}
variable {X : Spin}
variable {P : Spin × Velocity → ℝ}
open Fisher.Temporal.Dual

variable {Z Φ : ℝ → ℝ}

open Fisher.LocalCap

theorem third_slope (hf : LogSlice f c C a A L) (hi : information f ≤ I)
    (hB : Expected volume (fun v => f v^3) B) :
    Third (fun v => √(Temporal.slope f v)) (budget B I) := by
  have hh := control hf hB hi
  have hm := (slope_continuous hf).sqrt.measurable
  refine ⟨hm,fun _ => Real.sqrt_nonneg _,hh.avg.mono (hm.pow_const _)
    (fun _ => by positivity) (fun v => ?_)⟩
  have hs : ((√(Temporal.slope f v))^3)^2 = Temporal.slope f v ^ 3 := by
    rw [← pow_mul,mul_comm (3:ℕ),pow_mul,Real.sq_sqrt (slope_nonneg f v)]
  exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (hh.nn _) (hs.trans_le (major_cube hf v))

theorem product_zero (hf : LogSlice f c C a A L) (hi : information f ≤ I)
    (hB : Expected volume (fun v => f v^3) B) (hg : Admissible g) (hs : |s| ≤ π/2) :
    Expected ((spinLaw (-2)).prod volume) (fun z =>
      f (z.2 + kick s z.1) * f (partner z.2 z.1 - kick s z.1) * g z.2 ^ 2)
      (I*B + 2*I*1) := by
  have h₀ := hf.continuous
  have h₁ := hg.meas
  have hh := (hardy_outgoing hf hi (Third.ctl (f := f) ⟨h₀.measurable,
    fun _ => (hf.density.pos _).le,hB⟩) s).add (hardy_incoming hf hi hg.ctl hs)
  refine hh.mono (by fun_prop)
    (fun z => mul_nonneg (mul_nonneg (hf.density.pos _).le (hf.density.pos _).le)
      (sq_nonneg _)) (fun z => ?_)
  have hz := Fisher.Temporal.Dual.pair (pow_nonneg (hg.nn z.2) 3)
    (hf.density.pos (z.2 + kick s z.1)).le
    (show (g z.2 ^ 2)^3 ≤ (g z.2 ^ 3)^2 from le_of_eq (by ring))
  linarith only [mul_le_mul_of_nonneg_right hz (hf.density.pos (partner z.2 z.1 - kick s z.1)).le]

theorem product_first (hf : LogSlice f c C a A L) (hi : information f ≤ I)
    (hB : Expected volume (fun v => f v^3) B) (hg : Admissible g) (hs : |s| ≤ π/2) :
    Expected ((spinLaw (-2)).prod volume) (fun z =>
      Temporal.slope f (z.2 + kick s z.1) * f (partner z.2 z.1 - kick s z.1) * g z.2)
      (I*budget B I + 2*I*1) := by
  have h₀ := hf.continuous
  have h₁ := hg.meas
  have h₂ := slope_continuous hf
  have ha := control hf hB hi
  have hh := (hardy_outgoing hf hi ha s).add (hardy_incoming hf hi hg.ctl hs)
  refine hh.mono (by fun_prop)
    (fun z => mul_nonneg (mul_nonneg (slope_nonneg _ _) (hf.density.pos _).le)
      (hg.nn _)) (fun z => ?_)
  have hz := Fisher.Temporal.Dual.pair (ha.nn (z.2 + kick s z.1))
    (hg.nn z.2) (major_cube hf _)
  linarith only [mul_le_mul_of_nonneg_right hz (hf.density.pos (partner z.2 z.1 - kick s z.1)).le]

def lastCost (B I : ℝ) := pairCost B (budget B I) (budget B I*B) +
  pairCost 1 (budget B I) (8*(2*budget B I)*1)

theorem product_last (hf : LogSlice f c C a A L) (hi : information f ≤ I)
    (hB : Expected volume (fun v => f v^3) B) (hg : Admissible g) (hs : |s| ≤ π/2) :
    Expected ((spinLaw (-2)).prod volume) (fun z =>
      Temporal.slope f (partner z.2 z.1 - kick s z.1) * f (z.2 + kick s z.1) * g z.2)
      (lastCost B I) := by
  have h₀ := hf.continuous
  have h₁ := hg.meas
  have h₂ := slope_continuous hf
  have ha := third_slope hf hi hB
  have hb : Third f B := ⟨h₀.measurable,fun v => (hf.density.pos v).le,hB⟩
  have hc : Third g 1 := ⟨hg.meas,hg.nn,hg.cube⟩
  have hh := (hb.shifted ha s).add (hc.against ha hs)
  simp only [Real.sq_sqrt (slope_nonneg _ _)] at hh
  refine hh.mono (by fun_prop)
    (fun z => mul_nonneg (mul_nonneg (slope_nonneg _ _) (hf.density.pos _).le)
      (hg.nn _)) (fun z => ?_)
  have h (x y : ℝ) : x*y ≤ x^2+y^2 := by nlinarith [sq_nonneg (x-y)]
  linarith only [mul_le_mul_of_nonneg_right (h (f (z.2+kick s z.1)) (g z.2))
    (slope_nonneg f (partner z.2 z.1 - kick s z.1))]

end FengWangKac.Boltzmann.Continuation.Viscosity.FluxSpace
