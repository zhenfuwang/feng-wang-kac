import FengWangKac.BoltzmannPairLimitTransfer
import FengWangKac.BoltzmannHSUsLimit
import FengWangKac.BoltzmannMorreyControl
import FengWangKac.BoltzmannAngularPowers
import FengWangKac.BoltzmannDeflectionCut

/-! # A positive localized test with a one-sided fractional displacement bound -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Backward
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity Partial Partial.Smoothing
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix Relaxation
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}

def probe (ξ : Velocity) (r : ℝ) (v : Velocity) := exp (-‖v - ξ‖ / r)

theorem probe_pos (ξ : Velocity) (r : ℝ) (v : Velocity) : 0 < probe ξ r v := exp_pos _

theorem probe_le (hr : 0 < r) (ξ v : Velocity) : probe ξ r v ≤ 1 :=
  exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (norm_nonneg _)) hr.le)

theorem probe_meas (ξ : Velocity) (r : ℝ) : Measurable (probe ξ r) := by
  unfold probe
  fun_prop

theorem probe_lower (hr : 0 < r) (hv : ‖v-ξ‖ ≤ r) : exp (-1) ≤ probe ξ r v :=
  exp_le_exp.mpr ((le_div_iff₀ hr).mpr (by linarith))

theorem scalar (h : 0 ≤ s) (hd : 0 < δ) (he : δ ≤ 1) : 1 - exp (-s) ≤ s^δ := by
  rcases le_total s 1 with hs|hs
  · have h₁ : 1 - exp (-s) ≤ s := by linarith only [add_one_le_exp (-s)]
    refine h₁.trans ?_
    rcases h.eq_or_lt with h|h
    · rw [← h,zero_rpow hd.ne']
    exact (rpow_one s).symm.trans_le (rpow_le_rpow_of_exponent_ge h hs he)
  exact (sub_le_self _ (exp_pos _).le).trans (one_le_rpow hs hd.le)

theorem probe_drop (hr : 0 < r) (hd : 0 < δ) (he : δ ≤ 1)
    (hw : ‖w-v‖ ≤ s) (ξ : Velocity) :
    probe ξ r v - probe ξ r w ≤ (r⁻¹)^δ * s^δ * probe ξ r v := by
  have hs := (norm_nonneg _).trans hw
  have hh : exp (-(r⁻¹*s)) * probe ξ r v ≤ probe ξ r w := by
    rw [probe,probe,← exp_add,exp_le_exp,inv_mul_eq_div,← neg_div,← add_div]
    exact div_le_div_of_nonneg_right (by linarith only [norm_sub_le_norm_sub_add_norm_sub w v ξ,hw]) hr.le
  have hi := mul_le_mul_of_nonneg_right
    (scalar (mul_nonneg (inv_nonneg.mpr hr.le) hs) hd he) (probe_pos ξ r v).le
  rw [sub_mul,one_mul,mul_rpow (inv_nonneg.mpr hr.le) hs] at hi
  exact (sub_le_sub_left hh _).trans hi

theorem outgoing_drop (hr : 0 < r) (hd : 0 < δ) (he : δ ≤ 1)
    (ξ : Velocity) (p : Pair) (σ : Direction) :
    probe ξ r p.1 - probe ξ r (outgoing p σ).1 ≤
      (r⁻¹)^δ * deflection (p,σ)^δ * probe ξ r p.1 := by
  apply probe_drop hr hd he
  simpa only [outgoing_shift,add_sub_cancel_left] using shift_le_deflection p σ

end Continuation.Backward
end FengWangKac.Boltzmann
