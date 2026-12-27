import FengWangKac.SharpCrossPropagation
import FengWangKac.SharpSmoothTransferData
import FengWangKac.ParticleScoreUnique

/-! # The weak score supplied by the power estimate has finite shifted Fisher cost -/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Balance
open DualFlux

variable {N r : ℕ} {l L G H p M B D : ℝ} {f g ψ : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {φ X Y : Velocity → Velocity}


theorem shifted_square (h : TransferLaw P f) (hA : HasWeakScore P A)
    (hw : FiniteParticleFisher P) (hb : FluxBounds f G H) (hn : 1 ≤ N)
    (hg : g =ᵐ[volume] oneVelocity hn P) (hi : Integrable (fun v => bracket v^2 * g v)) :
    AEMeasurable (shiftScore f A) volume ∧
    ∀ i, Integrable (fun V => ‖shiftScore f A V i‖^2 * P V) := by
  have hu := h.pair.integrable_left
  have hm : AEMeasurable A volume := by
    apply aemeasurable_pi_lambda
    intro i
    refine (hu.aemeasurable.inv.smul (hA.integrable i).aemeasurable).congr ?_
    filter_upwards [h.positive] with V hv
    exact inv_smul_smul₀ hv.ne' _
  have hs : AEMeasurable (shiftScore f A) volume :=
    hm.sub (aemeasurable_pi_lambda _ fun i =>
      (hb.diff.continuous.comp (continuous_apply i)).aemeasurable)
  obtain ⟨Z,hZ,ih⟩ := hw.exists_weakScore hu h.pair.nonneg
  have he := hA.ae_eq_of_pos hZ h.positive
  refine ⟨hs,fun i => ?_⟩
  have mb : Measurable bracket := by unfold bracket; fun_prop
  have hj := (First.label_moment hn hu h.pair.nonneg h.exchangeable hg (mb.pow_const 2) hi i).1
  have hx := ((measurable_pi_apply i).comp_aemeasurable hs).norm.pow_const 2
  refine (((ih i).add'' (hj.const_mul (G^2))).const_mul 2).mono'
    (hx.aestronglyMeasurable.mul hu.aestronglyMeasurable) ?_
  filter_upwards [h.positive,he] with V hv hz
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hv.le),← mul_assoc (G^2),
    ← add_mul,← mul_assoc,← hz]
  refine mul_le_mul_of_nonneg_right ?_ hv.le
  have ha : ‖shiftScore f A V i‖ ≤ ‖A V i‖ + G * bracket (V i) :=
    (norm_sub_le (A V i) (logGradient f (V i))).trans (add_le_add le_rfl (hb.gradient _))
  refine (pow_le_pow_left₀ (norm_nonneg _) ha 2).trans ?_
  nlinarith only [sq_nonneg (‖A V i‖ - G * bracket (V i))]

theorem frame_exists (d : Slice l L G H f) (h : TransferLaw P f)
    (hA : HasWeakScore P A) (hw : FiniteParticleFisher P)
    (hn : 1 ≤ N) (hg : g =ᵐ[volume] oneVelocity hn P)
    (hi : Integrable (fun v => bracket v^2 * g v))
    (hp : 1 < p) (hp' : p ≤ 2) (hr : 0 < r) (hr' : 2-p + (r:ℝ)⁻¹ ≤ 1)
    (hs : 8*(8*(r:ℝ)+4) ≤ ↑(N/3))
    (hm : Integrable (powerDensity P (tensorDensity f) p) ∧
      (∫ V, powerDensity P (tensorDensity f) p V) ≤ M)
    (hd : Integrable (powerLossDensity P (tensorDensity f) (shiftScore f A) p)) :
    ∃ R, Frame l L G H p M r f P R A := by
  obtain ⟨R,hR⟩ := likelihood_exists h.pair d.profile.toPositiveDensity
  obtain ⟨ha,hb⟩ := shifted_square h hA hw d.flux hn hg hi
  exact ⟨R,d.lower,d.upper,d.profile,d.diff,d.flux,h.pair,h.exchangeable,hR,hp,hp',hr,hr',
    hs,hm.1,hm.2,hA,ha,hb,hd⟩

end FengWangKac.Sharp.Balance
