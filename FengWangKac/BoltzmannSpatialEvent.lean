import FengWangKac.BoltzmannSpatialFrozen

/-! # Transferring ordinary moving frames to the collision law -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Spatial
open LocalMass LocalMass.Interior LocalMass.Interior.Bootstrap
open LocalMass.Interior.Bootstrap.Flow
open Appendix.ClassicalUpgrade
open EndpointStrip
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y : ℝ}
variable {j k : ℕ} {H N Z G E P Q p q θ ξ α₀ β₀ δ₀ : ℝ}
variable {h y z x₁ v₁ w₁ : Velocity} {J J' : Spin} {ψ χ : Velocity → ℝ}
variable {F : Spin × Velocity → ℝ} {U : Velocity → ℝ} {A₀ : Spin → ℝ}

def emit (z : ℝ × Spin × Velocity) := eventAt z.2.2 z.1 z.2.1

theorem emit_meas : Measurable emit :=
  sample_measurable.comp ((measurable_snd.snd.prodMk measurable_fst).prodMk measurable_snd.fst)

theorem emit_preserving (b : Angular) : MeasurePreserving emit (frames b) (full b 0).law := by
  refine ⟨emit_meas,Measure.ext_of_lintegral _ fun F hF => ?_⟩
  rw [lintegral_map hF emit_meas,frames,law_spin b 0 hF]
  exact lintegral_prod _ (hF.comp emit_meas).aemeasurable

def work (ψ f : Velocity → ℝ) (x : Velocity) (p q : Pair) :=
  product f f p * (ψ (q.1-x) - ψ (p.1-x))

def weighted (γ : ℝ) (ψ f : Velocity → ℝ) (x : Velocity) (a : Event) :=
  speed (before a)^γ * work ψ f x (before a) (after a)

theorem weighted_meas (hf : Density f) (hp : Probe r ψ) (γ : ℝ) (x : Velocity) :
    Measurable (weighted γ ψ f x) :=
  ((continuous_speed.measurable.comp measurable_fst).pow_const γ).mul
    (((product_measurable hf).comp measurable_fst).mul
      ((hp.cont.measurable.comp (continuous_outgoing.fst.measurable.sub measurable_const)).sub
        (hp.cont.measurable.comp (measurable_fst.fst.sub measurable_const))))

theorem emit_eq (γ : ℝ) (ψ f : Velocity → ℝ) (x v : Velocity) (s : ℝ) (hJ : 0 < J.1) :
    weighted γ ψ f x (emit (s,J,v)) = action γ ψ f x s (J,v) := by
  change speed (v,(draw v s J).1)^γ * work ψ f x (v,(draw v s J).1)
    (outgoing (v,(draw v s J).1) (draw v s J).2) = _
  rw [draw_outgoing v s hJ,draw_partner]
  simp only [speed,relative,work,product,action,LocalMass.kick,partner,sub_sub_cancel,spoke_norm]
  ring

theorem weighted_rate (b : Angular) (γ : ℝ) (ψ f : Velocity → ℝ) (x : Velocity) (a : Event) :
    full b 0 a * weighted γ ψ f x a = full b γ a * work ψ f x (before a) (after a) := by
  rcases a with ⟨p,σ⟩
  by_cases h : speed p = 0
  · simp [full,isotropic,h]
  rw [full_eq h,full_eq h,Real.rpow_zero,weighted,before]
  ring

theorem work_formula (hf : Profile f M δ) (hp : Probe r ψ)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hc : ν₀ < 1) (hγ : VerySoft γ) (x : Velocity) :
    Integrable (fun a => work ψ f x (before a) (after a)) (full b γ).law ∧
    (∫ a, work ψ f x (before a) (after a) ∂(full b γ).law) =
      ∫ z, action γ ψ f x z.1 z.2 ∂frames b := by
  have hm := (weighted_meas hf.toDensity hp γ x).aestronglyMeasurable (μ := (full b 0).law)
  have he : weighted γ ψ f x ∘ emit =ᵐ[frames b] Function.uncurry (action γ ψ f x) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae (spinLaw_pos 0))] with z hz
    exact emit_eq γ ψ f x z.2.2 z.1 hz
  have hi := ((emit_preserving b).integrable_comp hm).mp
    ((action_int hf hp hb hc hγ x).congr he.symm)
  have hj := (full b 0).pair.law_integrable.mp hi
  have hk := ((full b 0).pair.law_integral (weighted γ ψ f x)).symm.trans
    ((integral_preserving (emit_preserving b) hm).symm.trans (integral_congr_ae he))
  refine ⟨(full b γ).pair.law_integrable.mpr (hj.congr (ae_of_all _ (weighted_rate b γ ψ f x))),
    ((full b γ).pair.law_integral _).trans ?_⟩
  exact (integral_congr_ae (ae_of_all _ (fun a => (weighted_rate b γ ψ f x a).symm))).trans hk

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
