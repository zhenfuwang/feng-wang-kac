import FengWangKac.BoltzmannHSErMirror

/-! # Angular costs for regular and translated factors -/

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
theorem pulse_gain (hZ : 1 ≤ Z) (hs : FoldAngle s) :
    Z*s^(1-d) ≤ Z^(3*d) * ((scale d Z*s)^(1-d)) := by
  have h₀ := zero_lt_one.trans_le hZ
  rw [Real.mul_rpow (scale_pos h₀ d).le hs.1.le,← mul_assoc,scale,
    ← Real.rpow_mul h₀.le,← Real.rpow_add h₀]
  exact mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_one_le hZ
    (show 1 ≤ 3*d+(1-2*d)*(1-d) by nlinarith [sq_nonneg d])) (Real.rpow_nonneg hs.1.le _)

theorem mirror_pulse (hf : Mod d (K*Z) f) (hu : ∀ w, |f w| ≤ K)
    (hd : Margin d) (hZ : 1 ≤ Z) (hγ : VerySoft γ) (hs : FoldAngle s) (J : Spin)
    (v : Velocity) :
    |Third.mirror γ s J f v| ≤ 16*K*Z^(3*d)*pulse d Z s*spinWeight J := by
  have hK := (abs_nonneg _).trans (hu 0)
  have h₀ := zero_lt_one.trans_le hZ
  have hp := hs.1
  have hw := spinWeight_one J
  have hh := zero_le_one.trans hw
  rcases le_total (scale d Z*s) 1 with he|he
  · have hm := mul_pos (scale_pos h₀ d) hp
    rw [pulse,min_eq_right (Real.rpow_le_one hm.le he hd.holder.1.le)]
    have ht : s ≤ 1 :=
      (le_mul_of_one_le_left hp.le (Real.one_le_rpow hZ (by linarith [hd.upper] :
        (0:ℝ) ≤ 1-2*d))).trans he
    have h₂ : s^2 ≤ s^(1-d) := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_ge hp ht (by linarith [hd.pos])
    refine (hf.mirror hd hγ hs J v).trans ?_
    have h₃ := mul_le_mul_of_nonneg_left (pulse_gain (d := d) hZ hs)
      (by positivity : 0 ≤ K*spinWeight J)
    have h₄ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ K*Z*spinWeight J)
    unfold tariff
    linarith only [h₃,h₄]
  rw [pulse,min_eq_left (Real.one_le_rpow he hd.holder.1.le),mul_one]
  have ht := Real.one_le_rpow hZ (by linarith [hd.pos] : 0 ≤ 3*d)
  refine (Third.mirror_uniform hu hγ hs J v).trans ?_
  exact (show 6*K ≤ 16*K by linarith).trans
    ((le_mul_of_one_le_right (by positivity) ht).trans
      (le_mul_of_one_le_right (by positivity) hw))

theorem product_estimate {F : ℝ → ℝ}
    (hf : Second 8 f L) (hg : Second 8 g M) (hb : b.Folded)
    (hγ : VerySoft γ) (hp : Expected (angleMeasure b) F P)
    (hn : Expected (spinLaw γ) (fun J => spinWeight J*|g (partner v J)|) N)
    (hs : ∀ s, FoldAngle s → 0 ≤ F s)
    (he : ∀ s, FoldAngle s → ∀ J, |Third.mirror γ s J f v| ≤ F s * spinWeight J) :
    |2 * Decay.collision (full b γ) f g v| ≤ P*N := by
  have hk : 0 ≤ N := (integral_nonneg fun J =>
    mul_nonneg (zero_le_one.trans (spinWeight_one J)) (abs_nonneg _)).trans hn.le
  rw [(frame hf hg hb hγ v).2,← Real.norm_eq_abs,mul_comm]
  have h₀ := hp.scale hk
  refine (norm_integral_le_of_norm_le h₀.integrable ?_).trans h₀.le
  filter_upwards [angleMeasure_range hb] with s ht
  have h₁ := hn.scale (hs s ht)
  rw [(pair_angle hf hg hγ v ht).2,mul_comm]
  refine (norm_integral_le_of_norm_le h₁.integrable ?_).trans h₁.le
  filter_upwards with J
  rw [Real.norm_eq_abs,angularProduct,abs_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (he s ht J) (abs_nonneg _)

theorem mod_collision (hf : Second 8 f L) (hg : Second 8 g M) (hb : b.Folded)
    (hγ : VerySoft γ) (hd : Margin d) (hw : Window b d W)
    (hm : Mod d K f)
    (hn : Expected (spinLaw γ) (fun J => spinWeight J*|g (partner v J)|) N) :
    |2 * Decay.collision (full b γ) f g v| ≤ 8*K*W*N := by
  have hK := hm.nonneg
  have hi : Expected (angleMeasure b) (tariff d) W := ⟨hw.small,hw.cost⟩
  exact product_estimate hf hg hb hγ (hi.scale (by positivity : 0 ≤ 8*K)) hn
    (fun _ hs => mul_nonneg (by positivity) (tariff_nonneg d hs))
    (fun _ hs J => hm.mirror hd hγ hs J v)


end Smoothing

end FengWangKac.Boltzmann.Continuation.Partial
