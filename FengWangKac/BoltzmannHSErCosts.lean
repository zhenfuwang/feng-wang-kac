import FengWangKac.BoltzmannHSErErrors

/-! # Cost of the translated partner relative to the angular penalty -/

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
def demand (d Z h : ℝ) := Z^(2*d)*h^(-(d^2))*height d Z h

def levy (b : Angular) (d Z h : ℝ) :=
  Z^(-2*d)*h^(3*d^2)*stripMass b d Z h * height d Z h

theorem levy_nonneg (b : Angular) (d : ℝ) (hZ : 0 < Z) (hh : 0 < h) :
    0 ≤ levy b d Z h := by
  have h₁ := height_pos hZ hh d
  have h₂ : 0 ≤ stripMass b d Z h := measureReal_nonneg
  unfold levy
  positivity

theorem height_demand (hd : Margin d) (hZ : 1 ≤ Z) (hh : h ∈ Ioc (0:ℝ) 1) :
    height d Z h ≤ demand d Z h := by
  have h₁ := Real.one_le_rpow hZ (by linarith [hd.pos] : 0 ≤ 2*d)
  have h₂ : 1 ≤ h^(-(d^2)) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2
      (neg_nonpos.mpr (sq_nonneg d))
  exact le_mul_of_one_le_left (height_pos (zero_lt_one.trans_le hZ) hh.1 d).le
    (one_le_mul_of_one_le_of_one_le h₁ h₂)

theorem Window.demand (hw : Window b d W)
    (hZ : 1 ≤ Z) (hh : h ∈ Ioc (0:ℝ) 1) (hi : 2*width d Z h ≤ π/2) :
    demand d Z h ≤ W*levy b d Z h := by
  have hz := zero_lt_one.trans_le hZ
  have h₀ := hh.1
  have hm := height_pos hz h₀ d
  calc
    _ = Z^(4*d)*(Z^(-2*d)*h^(-(d^2))*height d Z h) := by
      rw [Smoothing.demand,← mul_assoc,← mul_assoc,← Real.rpow_add hz]
      ring_nf
    _ ≤ (W*h^(4*d^2)*stripMass b d Z h) * (Z^(-2*d)*h^(-(d^2))*height d Z h) :=
      mul_le_mul_of_nonneg_right (hw.spread hZ hh hi) (by positivity)
    _ = _ := by
      rw [levy,show 3*d^2 = 4*d^2+ -(d^2) by ring,Real.rpow_add h₀]
      ring

theorem translation_collision (hf : Second 8 (Decay.translate ξ f) L)
    (hg : Second 8 (inc ξ f) M)
    (hγ : VerySoft γ) (hγ₀ : VerySoft γ₀) (he : γ₀ ≤ γ) (hb : b.Folded)
    (hp : PositiveDensity f) (hc : Continuous f) (ht : TranslationBound f K) (hk : 0 ≤ K)
    (hd : Margin d) (hr : 18*d ≤ 3+γ₀) (hZ : 1 ≤ Z) (hw : Window b d W)
    (hh : h ∈ Ioc (0:ℝ) 1) (hi : 2*width d Z h ≤ π/2) (hx : ‖ξ‖ ≤ h)
    (hm : ∀ w, |inc ξ f w| ≤ height d Z h)
    (hu : ∀ w, |f w| ≤ R) (ho : Mod d (R*Z) f) (v : Velocity) :
    |2 * Decay.collision (full b γ) (Decay.translate ξ f) (inc ξ f) v| ≤
      16*R*W*spinBudget γ₀ 1 K * levy b d Z h := by
  have hz := zero_lt_one.trans_le hZ
  have h₀ := hh.1
  have hR := (abs_nonneg _).trans (hu 0)
  have hW := hw.positive
  have hh' := height_pos hz h₀ d
  have h₁ : 0 ≤ stripMass b d Z h := measureReal_nonneg
  have h₂ := spinBudget_nonneg zero_le_one hk γ₀
  have h₃ : Expected (angleMeasure b) (pulse d Z) _ := ⟨hw.bounded hZ,hw.compare hZ hh hi⟩
  have h₄ := spin_translation hγ hγ₀ he hp hc ht hk hd hr hZ hh hx hm v
  have h₅ : 0 ≤ 16*R*Z^(3*d) := by positivity
  refine (product_estimate hf hg hb hγ (h₃.scale h₅) h₄ (fun _ hs =>
    mul_nonneg h₅ (pulse_range hz hs _).1.le)
    (fun _ hs J => mirror_pulse (ho.shift ξ) (fun w => hu (w+ξ)) hd hZ hγ hs J v)).trans ?_
  have ha : Z^(3*d)*Z^d*Z^(-6*d) = Z^(-2*d) := by
    rw [← Real.rpow_add hz,← Real.rpow_add hz]
    ring_nf
  have hl := Real.rpow_le_rpow_of_exponent_ge h₀ hh.2
    (show 3*d^2 ≤ 4*d^2 by nlinarith [sq_nonneg d])
  unfold levy
  rw [← ha]
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl
      (by positivity : 0 ≤ Z^(3*d)*Z^d*Z^(-6*d))) h₁) hh'.le)
        (by positivity : 0 ≤ 16*R*W*spinBudget γ₀ 1 K))
  exact le_of_eq (by ring)


end Smoothing

end FengWangKac.Boltzmann.Continuation.Partial
