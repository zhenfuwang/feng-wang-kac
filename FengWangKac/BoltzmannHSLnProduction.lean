import FengWangKac.BoltzmannHSLnClipped

/-! # Measurability and normalization of extended entropy production -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}



def charge (f : Velocity → ℝ) (x : Event) : ℝ≥0∞ :=
  change (product f f (after x)) (product f f (before x))

def production (b : Angular) (γ : ℝ) (f : Velocity → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, charge f x ∂(full b γ).law

private theorem after_meas : Measurable after := by
  have he : after = before ∘ reversal := funext fun x => (before_reverse x).symm
  rw [he]
  exact measurable_fst.comp reversal.measurable

theorem change_meas {E : Type*} [MeasurableSpace E] {F : E → ℝ} {G : E → ℝ}
    (hf : Measurable F) (hg : Measurable G) :
    Measurable (fun x => change (F x) (G x)) := by
  refine Measurable.iSup (fun n => ?_)
  unfold smoothChange
  fun_prop

theorem charge_meas (hf : Measurable f) : Measurable (charge f) := by
  have hm : Measurable (product f f) := (hf.comp measurable_fst).mul (hf.comp measurable_snd)
  exact change_meas (hm.comp after_meas) (hm.comp measurable_fst)

theorem production_events (b : Angular) (γ : ℝ) (hf : Measurable f) :
    production b γ f = ∫⁻ x, ENNReal.ofReal (full b γ x) * charge f x ∂events :=
  lintegral_withDensity_eq_lintegral_mul _
    (full b γ).measurable.ennreal_ofReal (charge_meas hf)

theorem production_meas (b : Angular) (γ : ℝ) (hu : Measurable (Function.uncurry u)) :
    Measurable (fun t => production b γ (u t)) := by
  haveI : SFinite events := Measure.prod.instSFinite (μ := (volume : Measure Pair))
    (ν := surface)
  have hm (P : Event → Pair) (hP : Measurable P) :
      Measurable (fun z : ℝ × Event => product (u z.1) (u z.1) (P z.2)) :=
    (hu.comp (measurable_fst.prodMk ((hP.comp measurable_snd).fst))).mul
      (hu.comp (measurable_fst.prodMk ((hP.comp measurable_snd).snd)))
  have hx (t : ℝ) : Measurable (u t) := by
    simpa only [Function.comp_def,Function.uncurry] using
      hu.comp (show Measurable (fun v : Velocity => (t,v)) from measurable_const.prodMk measurable_id)
  simp_rw [fun t => production_events b γ (hx t)]
  exact ((((full b γ).measurable.comp measurable_snd).ennreal_ofReal).mul
    (change_meas (hm _ after_meas) (hm before measurable_fst))).lintegral_prod_right'

theorem charge_of_positive (hf : PositiveDensity f) (x : Event) :
    charge f x = ENNReal.ofReal ((1/4:ℝ)*LongTime.dissipationDensity f x) := by
  rw [charge,change_pos (product_pos hf _) (product_pos hf _),
    smoothChange,add_zero,add_zero,LongTime.dissipationDensity,mul_assoc]

theorem production_eq (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ) :
    production b γ f = ENNReal.ofReal (dissipationRate b γ f) := by
  have hi := (full_dissipation hf hb hγ).1
  rw [production,dissipationRate,← integral_const_mul,ofReal_integral_eq_lintegral_ofReal
    (hi.const_mul _) (ae_of_all _ fun x => mul_nonneg (by norm_num)
      (dissipation_positive hf.density x))]
  exact lintegral_congr (charge_of_positive hf.density)

end Continuation.Viscosity
end FengWangKac.Boltzmann
