import FengWangKac.SharpDualTwistPart

/-! # Integrability of the full passive charge for the three-group test -/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace
namespace FengWangKac.Sharp.DualFlux
open Rosenthal Ghost Split

variable {N n m r : ℕ} {l L G H p M B D : ℝ} {f g : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A C F : Configuration N → Configuration N}
  {φ : Velocity → Velocity} {k : ℕ} {μ : Measure Velocity} {d : Layout N n k}


theorem charge_sum (μ : Measure Velocity) (φ : Velocity → Velocity) (d : Layout N n k)
    (V : Configuration N) :
    twistCharge μ φ (passive (trailing d) V) =
      (n:ℝ)⁻¹ • ∑ i, ∑ j, twistPart μ φ (V (Layout.first d i)) (V (Layout.second d j)) := by
  simp only [twistCharge,trailing_first,trailing_second,modeSum,twistRows,fluctuation,
    Function.comp_apply,map_smul,map_sum,← smul_sum,twistPart]

theorem charge_fourth [IsProbabilityMeasure μ] (hc : Continuous φ)
    (hi : Integrable bracket μ) (hb : Integrable (fun w => bracket w^2) μ)
    (ip : Integrable P) (hp : 0 ≤ᵐ[volume] P)
    (hx : ∀ j, Integrable (fun V => bracket (V j)^8 * P V))
    (hy : ∀ i, Integrable (fun V => ‖φ (V i)‖^8 * P V)) (d : Layout N n k) :
    Integrable (fun V => ‖twistCharge μ φ (passive (trailing d) V)‖^4 * P V) := by
  let Y (i j : Fin n) (V : Configuration N) :=
    twistPart μ φ (V (Layout.first d i)) (V (Layout.second d j))
  have hm (i j) : Measurable (Y i j) := by
    have ht : Measurable (fun V : Configuration N => (V (Layout.first d i),V (Layout.second d j))) :=
      (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    have hv := (twistPart_meas (μ := μ) hc).comp ht
    simpa only [Function.comp_def,Y] using hv
  have it (i j) : Integrable (fun V => ‖Y i j V‖^4 * P V) :=
    twistPart_fourth hc hi hb ip hp (Layout.first d i) (Layout.second d j) (hx _) (hy _)
  have hu (i) := fourth_sum_int ip hp (hm i) (it i)
  have hv (i) := Finset.measurable_fun_sum (f := Y i) univ fun j _ => hm i j
  have ht := fourth_sum_int ip hp hv hu
  simp only [charge_sum,norm_smul,mul_pow,mul_assoc]
  exact ht.const_mul _

theorem Frame.charge_fourth (h : Frame l L G H p M r f P R A)
    (t : Observable P f g φ D) (d : Layout N n k)
    (hx : Integrable (fun v => bracket v^8 * g v))
    (hy : Integrable (fun v => ‖φ v‖^8 * g v)) :
    let μ := (h.profile.toPositiveDensity.law : Measure Velocity)
    Integrable (fun V => ‖twistCharge μ φ (passive (trailing d) V)‖^4 * P V) := by
  have hi := (bracket_power h.lower h.upper h.profile (by decide : 0 < 1)).1
  simp only [pow_one] at hi
  have hb := (bracket_power h.lower h.upper h.profile (by decide : 0 < 2)).1
  have hm : Continuous bracket := by unfold bracket; fun_prop
  exact DualFlux.charge_fourth t.cont hi hb h.int h.pair.nonneg
    (fun j => (First.label_moment h.positive h.int h.pair.nonneg h.symm t.marginal
      (hm.pow 8).measurable hx j).1)
    (fun i => (First.label_moment h.positive h.int h.pair.nonneg h.symm t.marginal
      (t.cont.norm.pow 8).measurable hy i).1) d

end FengWangKac.Sharp.DualFlux
