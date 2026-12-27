import FengWangKac.SharpDualActiveMoment
import FengWangKac.SharpDualVectorIBP

/-! # Common power, score and reference data for the three duality estimates -/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace
namespace FengWangKac.Sharp.DualFlux
open Rosenthal Ghost Split

variable {N n m r : ℕ} {l L G H p M B D : ℝ} {f g : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A C F : Configuration N → Configuration N}
  {φ : Velocity → Velocity} {e : Split N n m} {q : Configuration n → AffineMode}

structure Frame (l L G H p M : ℝ) (r : ℕ) (f : Velocity → ℝ)
    (P R : Configuration N → ℝ) (A : Configuration N → Configuration N) : Prop where
  lower : 0 < l
  upper : 0 < L
  profile : GaussianProfile l L f
  diff : Differentiable ℝ f
  flux : FluxBounds f G H
  pair : EntropyPair P (tensorDensity f)
  symm : ExchangeableDensity P
  ratio : Likelihood profile.toPositiveDensity P R
  exponent : 1 < p
  subquad : p ≤ 2
  order : 0 < r
  match_order : 2-p + (r:ℝ)⁻¹ ≤ 1
  size : 8*(8*(r:ℝ)+4) ≤ ↑(N/3)
  power : Integrable (powerDensity P (tensorDensity f) p)
  power_bound : (∫ V, powerDensity P (tensorDensity f) p V) ≤ M
  weak : HasWeakScore P A
  meas : AEMeasurable (shiftScore f A) volume
  fisher : ∀ i, Integrable (fun V => ‖shiftScore f A V i‖^2 * P V)
  diss : Integrable (powerLossDensity P (tensorDensity f) (shiftScore f A) p)

namespace Frame

variable (h : Frame l L G H p M r f P R A)
include h

theorem third : 2 ≤ N/3 := by
  have hn : (2:ℝ) ≤ ↑(N/3) := by linarith [h.size,Nat.cast_nonneg (α := ℝ) r]
  exact_mod_cast hn

theorem two : 2 ≤ N := by have := h.third; omega

theorem positive : 0 < N := by have := h.two; omega

theorem int : Integrable P := by
  by_contra hi
  exact zero_ne_one ((integral_undef hi).symm.trans h.pair.mass)

theorem ell_pos : ∀ᵐ V ∂law (h.profile.toPositiveDensity.law : Measure Velocity) N,
    0 < ell V := by
  have hr : (1:ℝ) ≤ r := by exact_mod_cast h.order
  have hn : (↑(N/3) : ℝ) ≤ N := by exact_mod_cast Nat.div_le_self N 3
  exact (ell_moment h.lower h.upper (b := 1) zero_lt_one (by linarith [h.size]) h.profile).1

theorem compensate (hb : GroupBound e (h.profile.toPositiveDensity.law : Measure Velocity)
    R (2-p) f q B) (hm : N/3 ≤ m)
    (hq : Integrable (fun V => ‖q (passive e V)‖^4 * P V)) :
    Integrable (fun V => scorePair e (shiftScore f A) 0 q V * P V) ∧
    |∫ V, scorePair e (shiftScore f A) 0 q V * P V| ≤ 4 * √(M * B) := by
  have he := active_moment e h.lower h.upper h.profile h.ratio h.power
    (sub_nonneg.mpr h.subquad) h.order h.match_order (h.size.trans (by exact_mod_cast hm))
  have hd : TestData e P (shiftScore f A) q :=
    ⟨h.int,h.pair.nonneg,volume_of_product _ hb.active_pos,h.meas,hb.meas,
      scoreMajor_integrable he hq h.fisher⟩
  obtain ⟨hi,hb'⟩ := hb.div_major h.ratio h.flux h.power h.power_bound
  obtain ⟨it,ht⟩ := hd.vector_ibp h.flux h.weak hi
  exact ⟨it,ht.trans (mul_le_mul_of_nonneg_left
    (le_sqrt_of_sq_le hb') (by norm_num))⟩

end Frame

end FengWangKac.Sharp.DualFlux
