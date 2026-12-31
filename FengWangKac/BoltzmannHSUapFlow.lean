import FengWangKac.BoltzmannHSUapReverse
import FengWangKac.BoltzmannHSUxGap

/-! # One-sided ordering of the smoothed collision flow at different cutoff levels -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}
variable {J : ℝ} {W' : Rate} {E : Event → ℝ}

open Fluctuation

theorem flow_order (hh : Density h) (ha : UnitTest ψ) (hw : W.pair.Bounded R)
    (hw' : W'.pair.Bounded U) (hle : ∀ e, W' e ≤ W e) (hup : ∀ e, W e ≤ full b γ e)
    (hcost : Expected events (fun e => (full b γ e - W' e)*charge ψ h δ e) C) :
    flow W' h ψ - flow W h ψ ≤ C := by
  obtain ⟨h₁,h₂⟩ := debit_integral hw hh.integrable ha δ
  obtain ⟨h₃,h₄⟩ := debit_integral hw' hh.integrable ha δ
  have h₅ : Integrable (fun e => W e * debit h ψ δ e) events := W.pair.law_integrable.mp h₁
  have h₆ : Integrable (fun e => W' e * debit h ψ δ e) events := W'.pair.law_integrable.mp h₃
  have h₇ : (∫ e, W e * debit h ψ δ e ∂events) = -flow W h ψ :=
    (W.pair.law_integral (debit h ψ δ)).symm.trans h₂
  have h₈ : (∫ e, W' e * debit h ψ δ e ∂events) = -flow W' h ψ :=
    (W'.pair.law_integral (debit h ψ δ)).symm.trans h₄
  rw [show flow W' h ψ - flow W h ψ = -flow W h ψ - -flow W' h ψ by ring,← h₇,← h₈,
    ← integral_sub h₅ h₆]
  refine (integral_mono (h₅.sub' h₆) hcost.integrable fun e => ?_).trans hcost.le
  rw [← sub_mul]
  exact mul_le_mul_of_nonneg_left (debit_le hh.nonneg ha δ e) (sub_nonneg.mpr (hle e)) |>.trans
    (mul_le_mul_of_nonneg_right (sub_le_sub (hup e) (le_refl _))
      (charge_nn (fun v => (ha.range v).1) hh.nonneg _ e))

theorem approx_order (b : Angular) (γ : ℝ) (hm : m ≤ j) (e : Event) :
    approximate b γ m e ≤ approximate b γ j e := by
  refine cutoff_mono b γ (fraction_range j).1.le ?_ ((fraction_range m).2.trans
    (by linarith [Real.two_le_pi])) e
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)

theorem flow_cutoff (hf : LogSlice h c C a A L) (hγ : VerySoft γ) (hκ : VerySoft κ)
    (h₀ : κ < γ) (hb : FirstMoment b) (hi : information h ≤ H) (hH : 1 ≤ H)
    (ha : Admissible n h ϕ δ K M) (hK : 0 ≤ K) (hj : Tame n J)
    (hd : Affordable n γ δ ε M J) (hd' : Affordable n κ δ ε M J) (hm : m ≤ j) :
    flow (approximate b γ m) h (pull (kernel (n+1) δ) ϕ) -
      flow (approximate b γ j) h (pull (kernel (n+1) δ) ϕ) ≤
        coefficient K*H*tailPrice b γ κ (fraction m) :=
  flow_order (density_slice hf) ⟨ha.low.meas,ha.low.range⟩
    (approximate_bounded hb.folded hγ j) (approximate_bounded hb.folded hγ m)
    (approx_order b γ hm) (approximate_le b γ j)
    (charge_tail hf hγ hκ h₀ hb hi hH ha hK hj hd hd' (fraction_range m).1)

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
