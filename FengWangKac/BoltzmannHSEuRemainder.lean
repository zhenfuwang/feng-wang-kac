import FengWangKac.BoltzmannHSEtMixed

/-! # Control of all mixed Leibniz terms by a single cost -/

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
def mixedCost (k : ℕ) (R W γ₀ : ℝ) :=
  (16 + 8*(2^k+1))*R^2*W*radialConstant γ₀

theorem mixed_nonneg (k : ℕ) (R : ℝ) (hw : 0 ≤ W) (γ₀ : ℝ) :
    0 ≤ mixedCost k R W γ₀ :=
  mul_nonneg (by positivity) (radial_nonneg _)

theorem mixed_algebra (hd : Margin d) (hz : 1 ≤ Z) (hh : h ∈ Ioc (0:ℝ) 1)
    (hR : 0 < R) (hW : 0 < W) (k : ℕ) (γ₀ : ℝ) :
    8*(2*R*Z*h)*W*((R*Z^(2*d))*radialConstant γ₀) +
      8*R*W*((2^k+1)*R*height d Z h*h^(-(d^2))*radialConstant γ₀) ≤
      mixedCost k R W γ₀ * demand d Z h := by
  have hZ := zero_lt_one.trans_le hz
  have h₀ := hh.1
  have hY := radial_nonneg γ₀
  have h₁ : h ≤ h^(1-d) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge h₀ hh.2 (show 1-d ≤ 1 by linarith [hd.pos])
  have h₂ : 1 ≤ h^(-(d^2)) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge h₀ hh.2
      (neg_nonpos.mpr (sq_nonneg d))
  have h₃ := h₁.trans (le_mul_of_one_le_left (Real.rpow_nonneg h₀.le (1-d)) h₂)
  have ha := mul_le_mul_of_nonneg_left h₃
    (by positivity : 0 ≤ 16*R^2*Z*W*Z^(2*d)*radialConstant γ₀)
  have hb := mul_le_mul_of_nonneg_left
    (Real.one_le_rpow hz (show (0:ℝ) ≤ 2*d by linarith [hd.pos]))
    (by positivity : 0 ≤ 8*(2^k+1)*R^2*W*(Z*h^(1-d))*h^(-(d^2))*radialConstant γ₀)
  unfold mixedCost demand height
  linarith only [ha,hb]

theorem Family.cross (H : Family n k₀ d R Z f) (hf : Fast f)
    (hγ : VerySoft γ) (hγ₀ : VerySoft γ₀) (he : γ₀ ≤ γ) (hb : b.Folded)
    (hd : Margin d) (hk : Deep d k₀) (hw : Window b d W)
    (hz : 1 ≤ Z) (hh : h ∈ Ioc (0:ℝ) 1) (hx : ‖ξ‖ ≤ h) (v : Velocity)
    (hy : Fits ys 1) (hzs : Fits zs 1) (hl : ys.length + zs.length = n)
    (hn : 0 < zs.length) :
    2 * inc ξ (Decay.collision (full b γ) (directions ys f) (directions zs f)) v ≤
      mixedCost k₀ R W γ₀ * demand d Z h := by
  have h₀ := hx.trans hh.2
  have hi := hf.dirs hy
  have hj := hf.dirs hzs
  have h₁ : ys.length < n := by omega
  have h₂ : zs.length ≤ n := by omega
  have h₃ := simple_error (hi.increment h₀) hj hγ hγ₀ he hb hd hw
    (H.mixed hf hd hz hy h₁ hh hx) (H.size hd hk hz hzs h₂) v
  have h₄ := simple_error (hi.slide h₀) (hj.increment h₀) hγ hγ₀ he hb hd hw
    ((H.below ys hy h₁).1.shift ξ) (H.shift hd hk hz hzs h₂ hh hx) v
  rw [hi.step hj hγ hb h₀,Pi.add_apply,mul_add]
  exact (add_le_add h₃ h₄).trans (mixed_algebra hd hz hh H.positive hw.positive k₀ γ₀)

theorem Family.remainder (H : Family n k₀ d R Z f) (hf : Fast f)
    (hγ : VerySoft γ) (hγ₀ : VerySoft γ₀) (he : γ₀ ≤ γ) (hb : b.Folded)
    (hd : Margin d) (hk : Deep d k₀) (hw : Window b d W)
    (hz : 1 ≤ Z) (hh : h ∈ Ioc (0:ℝ) 1) (hx : ‖ξ‖ ≤ h) (v : Velocity)
    (hxs : Fits xs 1) (hL : xs.length = n) :
    2 * inc ξ (directions xs (Decay.collision (full b γ) f f)) v ≤
      2 * inc ξ (Decay.collision (full b γ) (directions xs f) f) v +
        2^n*(mixedCost k₀ R W γ₀ * demand d Z h) := by
  have hm := mixed_nonneg k₀ R hw.positive.le γ₀
  have hp := (height_pos (zero_lt_one.trans_le hz) hh.1 d).le.trans (height_demand hd hz hh)
  subst n
  exact derivative_lead hf hf hγ hb hxs ξ v (mul_nonneg hm hp)
    (fun _ _ hy hzs hl hn => H.cross hf hγ hγ₀ he hb hd hk hw hz hh hx v hy hzs hl hn)


end Smoothing

end FengWangKac.Boltzmann.Continuation.Partial
