import FengWangKac.BoltzmannHSErShift

/-! # Hölder increments under recoil -/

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
structure Mod (d M : ℝ) (f : Velocity → ℝ) : Prop where
  bound : ∀ v, |f v| ≤ M
  step : ∀ v ξ, |inc ξ f v| ≤ M*‖ξ‖^(1-d)

theorem Mod.nonneg (hf : Mod d M f) : 0 ≤ M :=
  (abs_nonneg _).trans (hf.bound 0)

theorem Mod.change (hf : Mod d M f) (hM : M ≤ K) : Mod d K f :=
  ⟨fun v => (hf.bound v).trans hM,fun v ξ =>
    (hf.step v ξ).trans (mul_le_mul_of_nonneg_right hM (by positivity))⟩

theorem Mod.shift (hf : Mod d M f) (ξ : Velocity) : Mod d M (Decay.translate ξ f) := by
  refine ⟨fun v => hf.bound (v+ξ),fun v z => ?_⟩
  rw [inc,Decay.translate,add_right_comm]
  exact hf.step (v+ξ) z

theorem mod_small (hd : Margin d) (hf : ∀ v, |f v| ≤ M)
    (hi : ∀ v ξ, ‖ξ‖ ≤ 1 → |inc ξ f v| ≤ K*‖ξ‖^(1-d))
    (hM : 2*M ≤ P) (hK : K ≤ P) : Mod d P f := by
  have hp := (abs_nonneg _).trans (hf 0)
  refine ⟨fun v => (hf v).trans (by linarith),fun v ξ => ?_⟩
  rcases le_total ‖ξ‖ 1 with h|h
  · exact (hi v ξ h).trans (mul_le_mul_of_nonneg_right hK (by positivity))
  exact (abs_sub _ _).trans ((add_le_add (hf _) (hf _)).trans
    ((show M+M ≤ P by linarith).trans (le_mul_of_one_le_right (by linarith)
      (Real.one_le_rpow h hd.holder.1.le))))

theorem recoil_mod (hd : Margin d) (hs : FoldAngle s) (J : Spin) :
    ‖recoil s J‖^(1-d) ≤ 2*s^(1-d)*spinWeight J := by
  have hh := spinWeight_one J
  have hw := zero_le_one.trans hh
  have ht := hs.1
  have hb := (hs.recoil_le J).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (sin_le ht.le) zero_le_two) (spinWeight_abs J)
    (abs_nonneg _) (by positivity))
  refine (Real.rpow_le_rpow (norm_nonneg _) hb hd.holder.1.le).trans ?_
  rw [Real.mul_rpow (by positivity) hw,Real.mul_rpow zero_le_two ht.le]
  have h₁ : (2:ℝ)^(1-d) ≤ 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hd.holder.2.le
  have h₂ : (spinWeight J)^(1-d) ≤ spinWeight J := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hh hd.holder.2.le
  exact mul_le_mul (mul_le_mul_of_nonneg_right h₁ (by positivity)) h₂
    (by positivity) (by positivity)

theorem Mod.mirror (hf : Mod d M f) (hd : Margin d) (hγ : VerySoft γ)
    (hs : FoldAngle s) (J : Spin) (v : Velocity) :
    |Third.mirror γ s J f v| ≤ 8*M*tariff d s*spinWeight J := by
  have hM := hf.nonneg
  have hh := hs.1
  have hw := spinWeight_one J
  have hu := zero_le_one.trans hw
  have hi := zero_le_one.trans (hs.gain_ge hγ)
  have ht := pow_le_pow_left₀ hs.sin_nonneg (sin_le hs.1.le) 2
  have hb := (hf.step v (recoil s J)).trans
    (mul_le_mul_of_nonneg_left (recoil_mod hd hs J) hM)
  have ha := hf.step v (-recoil s J)
  rw [norm_neg] at ha
  have hc := ha.trans (mul_le_mul_of_nonneg_left (recoil_mod hd hs J) hM)
  have hj := (hs.gain_defect hγ).trans
    (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2))
  have he : Third.mirror γ s J f v =
      gainFactor γ s * (inc (recoil s J) f v + inc (-recoil s J) f v) +
      (gainFactor γ s - 1)*(2*f v) := by unfold Third.mirror inc; ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hi,abs_mul,abs_mul,abs_of_pos (show (0:ℝ) < 2 from two_pos)]
  refine (add_le_add (mul_le_mul (hs.gain_le hγ)
    ((abs_add_le _ _).trans (add_le_add hb hc)) (abs_nonneg _) zero_le_two)
    (mul_le_mul hj (mul_le_mul_of_nonneg_left (hf.bound v) zero_le_two)
      (by positivity) (by positivity))).trans ?_
  unfold tariff
  linarith only [mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ M*s^2),
    show 0 ≤ M*s^2 by positivity]


end Smoothing

end FengWangKac.Boltzmann.Continuation.Partial
