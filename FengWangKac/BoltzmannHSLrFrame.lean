import FengWangKac.BoltzmannHSLqGlobal
import FengWangKac.BoltzmannHSEkDualCollision

/-! # Absolute collision observables in angle and moving frame coordinates -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory LongTime Appendix
open Sharp.Sobolev

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {q : ℝ → Velocity → ℝ} {γ' : ℝ}
variable {G J H : Velocity → Velocity} {Gs : ℕ → Velocity → Velocity}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {μ' : Measure Ω'}
variable {V W : Ω → Velocity} {Vs Ws : ℕ → Ω → Velocity}
variable {𝒰 : Ultrafilter ℕ}

variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}


open Appendix.Regularized

variable {W₀ : Rate} {F F' : Event → ℝ} {X₀ : Spin}
variable {V₀ : Event} {M₀ : ℝ≥0∞}


def eventAt (v : Velocity) (s : ℝ) (x : Spin) : Event := Decay.fixFirst v (draw v s x)

theorem sample_measurable :
    Measurable (fun z : (Velocity × ℝ) × Spin => eventAt z.1.1 z.1.2 z.2) := by
  have hm : Measurable (fun z : (Velocity × ℝ) × Spin => scatterPair z.1.2 z.2.2) :=
    measurable_scatterPair.comp (measurable_fst.snd.prodMk measurable_snd.snd)
  exact (measurable_fst.fst.prodMk (measurable_fst.fst.sub
    (measurable_snd.fst.smul (measurable_subtype_coe.comp hm.fst)))).prodMk hm.snd

theorem law_impact (b : Angular) (γ : ℝ) {P : Event → ℝ≥0∞} (hm : Measurable P) :
    (∫⁻ x, P x ∂(full b γ).law) =
      ∫⁻ v, ∫⁻ p, P (Decay.fixFirst v p) ∂partnerLaw b γ v := by
  have hp := (measurePreserving_prodAssoc (volume : Measure Velocity)
    (volume : Measure Velocity) surface).symm
  have hw := (full b γ).measurable.ennreal_ofReal
  rw [show (full b γ).law = events.withDensity (fun x => ENNReal.ofReal (full b γ x)) by rfl,
    lintegral_withDensity_eq_lintegral_mul _ hw hm]
  refine (hp.lintegral_comp (hw.mul hm)).symm.trans ?_
  refine (lintegral_prod _ ((hw.mul hm).comp hp.measurable).aemeasurable).trans ?_
  apply lintegral_congr
  intro v
  exact (lintegral_withDensity_eq_lintegral_mul _
    (measurable_partnerRate b γ v).ennreal_ofReal (hm.comp (Decay.fixFirst_meas v))).symm

theorem law_spin (b : Angular) (γ : ℝ) {P : Event → ℝ≥0∞} (hm : Measurable P) :
    (∫⁻ x, P x ∂(full b γ).law) =
      ∫⁻ s, ∫⁻ z : Spin × Velocity, P (eventAt z.2 s z.1)
        ∂(spinLaw γ).prod volume ∂angleMeasure b := by
  have hv (v : Velocity) : (∫⁻ p, P (Decay.fixFirst v p) ∂partnerLaw b γ v) =
      ∫⁻ s, ∫⁻ x, P (eventAt v s x) ∂spinLaw γ ∂angleMeasure b := by
    have h := hm.comp (Decay.fixFirst_meas v)
    refine ((draw_preserving b γ v).lintegral_comp h).symm.trans ?_
    exact lintegral_prod _ (h.comp (measurable_draw v)).aemeasurable
  have he (s : ℝ) : Measurable (fun z : Spin × Velocity => P (eventAt z.2 s z.1)) :=
    (hm.comp sample_measurable).comp
      ((measurable_snd.prodMk measurable_const).prodMk measurable_fst)
  rw [law_impact b γ hm]
  simp_rw [hv,fun s => lintegral_prod_symm _ ((he s).aemeasurable (μ := (spinLaw γ).prod volume))]
  exact lintegral_lintegral_swap ((hm.comp sample_measurable).lintegral_prod_right'
    (ν := spinLaw γ)).aemeasurable

end Continuation.Viscosity
end FengWangKac.Boltzmann
