import FengWangKac.SharpBalanceExponential
import FengWangKac.SpatialProfile

/-! # Identifying and estimating the mean drift -/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Balance
open DualFlux

variable {N r : ℕ} {l L G H p M B D : ℝ} {f g ψ : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {φ X Y : Velocity → Velocity}


variable {c Q C : ℝ}

def meanCost (l L G H : ℝ) :=
  (3*G + 5*H) * (L * exp (l/3) / (l/3)) * fluxEnvelopeMass (2*(l/3))

theorem drift_eq (h : Frame l L G H p M r f P R A) (φ : Velocity → Velocity) :
    let μ := (h.profile.toPositiveDensity.law : Measure Velocity)
    drift μ f φ = fun v => ⟪φ v,meanFlux f v⟫_ℝ := by
  intro μ
  funext v
  have hi := h.flux.weighted_integrable (h.profile.fluxWeight h.lower h.upper) v
  have he : (∫ w, ⟪φ v,f w • collisionFlux f v w⟫_ℝ) = ⟪φ v,meanFlux f v⟫_ℝ :=
    (innerSL ℝ (φ v)).integral_comp_comm hi
  rw [drift,← he,h.profile.toPositiveDensity.integral_law]
  simp only [Skew.transport,real_inner_smul_right,mul_comm]

theorem drift_action (h : Frame l L G H p M r f P R A) (t : Observable P f g φ D)
    (hf : ContDiff ℝ ∞ f) (hs : Measurable (g+f)) (hc : 0 < c) (hq : Common.Tail (g+f) c Q) :
    let μ := (h.profile.toPositiveDensity.law : Measure Velocity)
    Measurable (drift μ f φ) ∧ Integrable (fun v => drift μ f φ v * g v) ∧
    |∫ v, drift μ f φ v * g v| ≤ meanCost l L G H * expCost c Q 0 * √D := by
  intro μ
  have hm := (h.profile.meanFlux_regular h.lower h.upper (hf.of_le
    (WithTop.coe_le_coe.mpr (show (1 + 1 : ℕ∞) ≤ ⊤ from le_top))) h.flux).continuous
  have hu (v) : ‖meanFlux f v‖ ≤ meanCost l L G H :=
    h.flux.weighted_norm (h.profile.fluxWeight h.lower h.upper) v
  rw [drift_eq h φ]
  refine ⟨(t.cont.inner hm).measurable,exp_test h t hs hc hq
    ((norm_nonneg _).trans (hu 0)) hm.measurable ?_⟩
  intro v
  simpa using hu v

theorem error_action (h : Frame l L G H p M r f P R A) (t : Observable P f g φ D)
    (hs : Measurable (g+f)) (hc : 0 < c) (hq : Common.Tail (g+f) c Q)
    (hx : Measurable X) (hC : 0 < C)
    (he : ∀ v, ‖X v‖ ≤ C/N * exp ((2+C)*bracket v)) :
    Integrable (fun v => ⟪φ v,X v⟫_ℝ * g v) ∧
    |∫ v, ⟪φ v,X v⟫_ℝ * g v| ≤ C * expCost c Q (2+C) / N * √D := by
  obtain ⟨hi,hb⟩ := exp_test h t hs hc hq (div_nonneg hC.le (Nat.cast_nonneg N)) hx he
  exact ⟨hi,hb.trans_eq (by ring)⟩

end FengWangKac.Sharp.Balance
