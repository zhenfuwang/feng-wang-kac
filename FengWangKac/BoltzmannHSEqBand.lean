import FengWangKac.BoltzmannHSEqAngle

/-! # Angular gain from a shrinking comparison band -/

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
theorem strip_finite (hb : PowerAngles b β ν₀ (π/2) l D)
    (hZ : 0 < Z) (hh : 0 < h) (hw : 2*width d Z h ≤ π/2) :
    angleMeasure b (band (width d Z h)) ≠ ⊤ :=
  (band_measure hb (width_pos hZ hh _) hw).1

theorem strip_lower (hb : PowerAngles b β ν₀ (π/2) l D)
    (hd : Admits d ν₀) (hZ : 0 < Z) (hh : h ∈ Ioc (0:ℝ) 1)
    (hw : 2*width d Z h ≤ π/2) :
    bandCost l 1 ν₀*(scale d Z)^ν₀ ≤ h^(4*d^2)*stripMass b d Z h := by
  have hs := scale_pos hZ d
  have hp := bandCost_pos hb.lower_pos zero_lt_one ν₀
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((Dominates.refl hb).band_mass hb (width_pos hZ hh.1 _) hw).2
    (Real.rpow_nonneg hh.1.le _))
  have h₁ : 1 ≤ h^(4*d^2+d*(-ν₀)) := by
    have ht := mul_le_mul_of_nonneg_left hd.lower hd.pos.le
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2
        (show 4*d^2+d*(-ν₀) ≤ 0 by nlinarith [sq_nonneg d])
  rw [Real.rpow_add hh.1,Real.rpow_mul hh.1.le d (-ν₀)] at h₁
  rw [width,Real.mul_rpow (inv_pos.mpr hs).le (Real.rpow_nonneg hh.1.le _),
    Real.inv_rpow hs.le,Real.rpow_neg hs.le,inv_inv]
  exact (le_mul_of_one_le_right (mul_pos hp (Real.rpow_pos_of_pos hs ν₀)).le h₁).trans_eq
    (by ring)

theorem scale_bound (hd : Admits d ν₀) (hZ : 1 ≤ Z) :
    Z^(4*d) ≤ (scale d Z)^ν₀ ∧ (scale d Z)^(ν₀+d) ≤ Z^d*(scale d Z)^ν₀ := by
  have hp := zero_lt_one.trans_le hZ
  unfold scale
  rw [← Real.rpow_mul hp.le,← Real.rpow_mul hp.le,← Real.rpow_add hp]
  constructor
  · apply Real.rpow_le_rpow_of_exponent_le hZ
    have hm := mul_le_mul (show (1:ℝ)/2 ≤ 1-2*d by linarith [hd.upper])
      hd.lower (by linarith [hd.pos]) (by linarith [hd.upper])
    linarith
  apply Real.rpow_le_rpow_of_exponent_le hZ
  nlinarith [sq_nonneg d]

structure Window (b : Angular) (d P : ℝ) : Prop where
  positive : 0 < P
  small : Integrable (tariff d) (angleMeasure b)
  cost : (∫ s, tariff d s ∂angleMeasure b) ≤ P
  finite : ∀ {Z h}, 1 ≤ Z → h ∈ Ioc (0:ℝ) 1 → 2*width d Z h ≤ π/2 →
    angleMeasure b (band (width d Z h)) ≠ ⊤
  spread : ∀ {Z h}, 1 ≤ Z → h ∈ Ioc (0:ℝ) 1 → 2*width d Z h ≤ π/2 →
    Z^(4*d) ≤ P*h^(4*d^2)*stripMass b d Z h
  bounded : ∀ {Z}, 1 ≤ Z → Integrable (pulse d Z) (angleMeasure b)
  compare : ∀ {Z h}, 1 ≤ Z → h ∈ Ioc (0:ℝ) 1 → 2*width d Z h ≤ π/2 →
    (∫ s, pulse d Z s ∂angleMeasure b) ≤ P*Z^d*h^(4*d^2)*stripMass b d Z h

theorem window (hb : PowerAngles b β ν₀ (π/2) l D)
    (hd : Admits d ν₀) : ∃ P, Window b d P := by
  let C := bandCost l 1 ν₀
  let M := ∫ s, s^(ν₀+d) ∂angleMeasure b
  let U := ∫ s, tariff d s ∂angleMeasure b
  have hc : 0 < C := bandCost_pos hb.lower_pos zero_lt_one ν₀
  let P := max U ((1+|M|)/C)
  have hp : 0 < P := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hpc : 1+|M| ≤ P*C := (div_le_iff₀ hc).mp (le_max_right _ _)
  refine ⟨P,hp,tariff_int hb hd,le_max_left _ _,fun hZ hh hw =>
    strip_finite hb (zero_lt_one.trans_le hZ) hh.1 hw,?_,
    fun hZ => (pulse_int hb hd (zero_lt_one.trans_le hZ)).1,?_⟩
  · intro Z h hZ hh hw
    have ht := scale_pos (zero_lt_one.trans_le hZ) d
    have hl := strip_lower hb hd (zero_lt_one.trans_le hZ) hh hw
    have hl' : C * (scale d Z)^ν₀ ≤ _ := hl
    exact (scale_bound hd hZ).1.trans ((le_mul_of_one_le_left
      (Real.rpow_nonneg ht.le ν₀) (show 1 ≤ P*C by linarith [abs_nonneg M])).trans
        (by rw [mul_assoc, mul_assoc P]; gcongr))
  intro Z h hZ hh hw
  have h₀ := zero_lt_one.trans_le hZ
  have ht := scale_pos h₀ d
  have hl := strip_lower hb hd h₀ hh hw
  change C * (scale d Z)^ν₀ ≤ _ at hl
  refine (pulse_int hb hd h₀).2.trans ?_
  calc
    _ ≤ (Z^d*(scale d Z)^ν₀) * (P*C) :=
      (mul_le_mul_of_nonneg_left (show M ≤ P*C by linarith [le_abs_self M])
        (Real.rpow_nonneg ht.le _)).trans
          (mul_le_mul_of_nonneg_right ((scale_bound hd hZ).2) (by positivity : 0 ≤ P*C))
    _ = P*Z^d*(C*(scale d Z)^ν₀) := by ring
    _ ≤ P*Z^d*(h^(4*d^2)*stripMass b d Z h) := by gcongr
    _ = _ := by ring


end Smoothing

end FengWangKac.Boltzmann.Continuation.Partial
