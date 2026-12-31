import FengWangKac.BoltzmannHSUakProducts

/-! # Dual cubic variation at the radial exponent minus three -/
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

theorem down (hm : Measurable P) (hn : ∀ z, 0 ≤ P z)
    (h : Expected ((spinLaw (-2)).prod volume) P K) :
    Expected ((spinLaw (-3)).prod volume) (fun z => |z.1.1| * P z) K := by
  rw [show (-2:ℝ) = -3+1 by norm_num] at h
  simpa only [Real.rpow_one] using shift_expected hm hn h

def motionCost (B I : ℝ) := I*budget B I + 2*I*1 + lastCost B I

theorem endpoint_motion (hf : LogSlice f c C a A L) (hi : information f ≤ I)
    (hB : Expected volume (fun v => f v^3) B) (hg : Admissible g) (hs : |s| ≤ π/2) :
    Expected ((spinLaw (-3)).prod volume) (fun p => Temporal.motion f s p * g p.2)
      (motionCost B I) := by
  have h₀ := hf.continuous
  have h₁ := hg.meas
  have h₂ := slope_continuous hf
  have he (x : Spin × Velocity) : Temporal.motion f s x * g x.2 = |x.1.1| *
      (Temporal.slope f (x.2 + kick s x.1) * f (partner x.2 x.1 - kick s x.1) * g x.2
      + Temporal.slope f (partner x.2 x.1 - kick s x.1) * f (x.2 + kick s x.1) * g x.2) := by
    rw [motion_formula f s x.1 x.2]
    ring
  simp only [he]
  refine down (by fun_prop) (fun z => ?_) ((product_first hf hi hB hg hs).add
    (product_last hf hi hB hg hs))
  exact add_nonneg (mul_nonneg (mul_nonneg (slope_nonneg _ _) (hf.density.pos _).le) (hg.nn _))
    (mul_nonneg (mul_nonneg (slope_nonneg _ _) (hf.density.pos _).le) (hg.nn _))

theorem endpoint_variation (hf : LogSlice f c C a A L) (hi : information f ≤ I)
    (hB : Expected volume (fun v => f v^3) B) (hg : Admissible g) (hs : |s| ≤ π/2) :
    Expected ((spinLaw (-3)).prod volume) (fun x => |Decay.spinChange f x.2 s x.1| * g x.2)
      (motionCost B I * |s|) := by
  have hr : ∀ t ∈ uIcc 0 s, |t| ≤ π/2 := by
    intro t ht
    obtain ⟨h₁,h₂⟩ := abs_le.mp hs
    have hh : uIcc 0 s ⊆ Icc (-(π/2)) (π/2) :=
      uIcc_subset_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩ ⟨h₁,h₂⟩
    exact abs_le.mpr (hh ht)
  have hj := Temporal.interval (P := fun x : ℝ × Spin × Velocity => Temporal.motion f x.1 x.2 * g x.2.2)
    (s := 0) (t := s)
    ((motion_continuous hf).measurable.mul (hg.meas.comp measurable_snd.snd))
    (fun x => mul_nonneg (density_nonneg hf _ _) (hg.nn _))
    (fun r ht => endpoint_motion hf hi hB hg (hr r ht))
  rw [zero_sub,abs_neg] at hj
  refine hj.mono
    ((change_continuous hf continuous_snd continuous_const continuous_fst).abs.measurable.mul
      (hg.meas.comp measurable_snd)) (fun x => mul_nonneg (abs_nonneg _) (hg.nn _)) ?_
  intro x
  dsimp only
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (change_le hf x.2 x.1 s) (hg.nn _)

def massCost (B I : ℝ) := 2 * (I*B + 2*I*1)

theorem endpoint_mass (hf : LogSlice f c C a A L) (hi : information f ≤ I)
    (hB : Expected volume (fun v => f v^3) B) (hg : Admissible g) (hs : |s| ≤ π/2) :
    Expected ((spinLaw (-3)).prod volume) (fun p =>
      |p.1.1| * |Decay.spinChange f p.2 s p.1| * g p.2 ^ 2)
      (massCost B I) := by
  have h₁ := product_zero hf hi hB hg hs
  have h₂ := product_zero hf hi hB hg (show |(0 : ℝ)| ≤ π/2 by rw [abs_zero]; positivity)
  rw [massCost,two_mul]
  simp only [mul_assoc |(_ : Spin).1|]
  refine down
    ((change_continuous hf continuous_snd continuous_const continuous_fst).abs.measurable.mul
      ((hg.meas.comp measurable_snd).pow_const _)) (fun _ => by positivity) ?_
  refine (h₁.add h₂).mono
    ((change_continuous hf continuous_snd continuous_const continuous_fst).abs.measurable.mul
      ((hg.meas.comp measurable_snd).pow_const _)) (fun _ => by positivity) (fun x => ?_)
  have he (x : Spin) : kick 0 x = 0 := by simp [kick]
  simp only [Decay.spinChange, he, add_zero, sub_zero, ← add_mul]
  have hm (v w : Velocity) : 0 ≤ f v * f w := mul_nonneg (hf.density.pos v).le (hf.density.pos w).le
  exact mul_le_mul_of_nonneg_right
    ((abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hm _ _),abs_of_nonneg (hm _ _)]))
    (sq_nonneg _)

end FengWangKac.Boltzmann.Continuation.Viscosity.FluxSpace
