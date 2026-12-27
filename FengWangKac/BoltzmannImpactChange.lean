import FengWangKac.BoltzmannTiltedKernel

/-! # Transport of signed and absolute collision integrals to physical variables -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Boltzmann

variable {b : Angular} {ε γ ν θ s t r c a L C T R m M : ℝ}
variable {σ τ ω e d : Direction} {v w y z : Velocity} {p : Pair}
variable {f g h : Velocity → ℝ} {β : ℝ → ℝ}

open Sums Higher HigherBernstein Bernstein
open scoped ContDiff

variable {P A B : Velocity → ℝ} {I J K : Word} {i j : Fin 3}
variable {n k : ℕ} {x : Spin} {L₀ K₀ Λ : ℝ}
variable {ρ : Measure ℝ} {δ : ℝ}

def dressed (a : ℝ) (h : Velocity → ℝ) (v : Velocity) := thermal a 0 v * h v

theorem continuous_dressed (a : ℝ) (hh : Continuous h) : Continuous (dressed a h) :=
  (continuous_thermal _ _).mul hh

def impactMap (v : Velocity) (z : Spin × ℝ) := draw v z.2 z.1

theorem impactMap_preserving (b : Angular) (γ : ℝ) (v : Velocity) :
    MeasurePreserving (impactMap v) ((spinLaw γ).prod (angleMeasure b)) (partnerLaw b γ v) :=
  (draw_preserving b γ v).comp Measure.measurePreserving_swap

theorem impact_integral (b : Angular) (γ : ℝ) (v : Velocity) {F : Impact → ℝ} (hm : Measurable F) :
    (∫ z, F (impactMap v z) ∂(spinLaw γ).prod (angleMeasure b)) =
      ∫ p, partnerRate b γ v p * F p ∂volume.prod surface := by
  rw [integral_preserving (impactMap_preserving b γ v) hm.aestronglyMeasurable,partnerLaw,
    integral_withDensity_eq_integral_toReal_smul (measurable_partnerRate b γ v).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hp (p) : 0 ≤ partnerRate b γ v p := (full b γ).nonneg _
  simp only [ENNReal.toReal_ofReal (hp _),smul_eq_mul]

theorem impact_integrable (b : Angular) (γ : ℝ) (v : Velocity) {F : Impact → ℝ} (hm : Measurable F) :
    Integrable (fun z => F (impactMap v z)) ((spinLaw γ).prod (angleMeasure b)) ↔
      Integrable (fun p => partnerRate b γ v p * F p) (volume.prod surface) := by
  refine ((impactMap_preserving b γ v).integrable_comp hm.aestronglyMeasurable).trans ?_
  rw [partnerLaw,integrable_withDensity_iff_integrable_smul'
    (measurable_partnerRate b γ v).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hp (p) : 0 ≤ partnerRate b γ v p := (full b γ).nonneg _
  simp only [ENNReal.toReal_ofReal (hp _),smul_eq_mul]

def impactChange (f : Velocity → ℝ) (v : Velocity) (p : Impact) :=
  product f f (outgoing (v,p.1) p.2) - product f f (v,p.1)

theorem measurable_impactChange (hf : Continuous f) (v : Velocity) :
    Measurable (impactChange f v) := by
  have hp : Continuous (product f f) := (hf.comp continuous_fst).mul (hf.comp continuous_snd)
  exact ((hp.comp (continuous_outgoing.comp
    ((continuous_const.prodMk continuous_fst).prodMk continuous_snd))).sub
      (hp.comp (continuous_const.prodMk continuous_fst))).measurable

theorem impactChange_draw (a : ℝ) (h : Velocity → ℝ) (v : Velocity) (s : ℝ) (hx : 0 < x.1) :
    impactChange (dressed a h) v (draw v s x) =
      thermal a 0 v * spinFlux (thermal a 0) h h v s x := by
  have he := thermal_equilibrium a 0 (v,(draw v s x).1) (draw v s x).2
  rw [draw_outgoing v s hx,draw_partner] at he
  rw [impactChange,draw_outgoing v s hx,draw_partner]
  simp only [product,dressed,spinFlux,spinGain,spinLoss] at he ⊢
  linear_combination h (v+kick s x) * h (partner v x - kick s x) * he

theorem impactChange_ae (γ a : ℝ) (h : Velocity → ℝ) (v : Velocity) :
    (fun z => impactChange (dressed a h) v (impactMap v z)) =ᵐ[(spinLaw γ).prod ρ]
      fun z => thermal a 0 v * spinFlux (thermal a 0) h h v z.2 z.1 := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (spinLaw_pos γ)] with z hz
  exact impactChange_draw a h v z.2 hz

end FengWangKac.Boltzmann
