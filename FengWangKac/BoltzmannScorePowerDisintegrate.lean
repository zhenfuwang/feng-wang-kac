import FengWangKac.BoltzmannScorePowerArc
import FengWangKac.BoltzmannWeightedCapChoice

/-! # Velocity decomposition of weighted Fisher dissipation -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace ScorePower
open Appendix.ClassicalUpgrade hiding sample
open Fisher Fisher.LocalCap Appendix.Regularized Appendix.Regularized.Transport
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x y z ξ ζ h : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i j k : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y H N Z G E Q p q θ c₀ A₀ R₀ L₀ : ℝ}
variable {J J' : Spin} {V W : Frame} {e e' σ : Direction}
variable {F : Spin → ℝ} {ψ : ℝ → ℝ} {P₀ : ℝ → Spin → ℝ}
open LocalMass.Interior.Bootstrap.Flow

open Spatial
variable (j : ℕ)

def diffusion (γ : ℝ) (f : Velocity → ℝ) (x : Velocity) (s : ℝ) (J : Spin) :=
  |J.1|^γ * PowerWeight.Retained.cost j f (emit (s,J,x))

def hour (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (x : Velocity) :=
  ∫ z, diffusion j γ f x z.1 z.2 ∂Spatial.angular b

theorem diffusion_nonneg (hf : PositiveDensity f) (γ : ℝ) (x : Velocity) (s : ℝ) (J : Spin) :
    0 ≤ diffusion j γ f x s J :=
  mul_nonneg (by positivity) (PowerWeight.Retained.cost_nonneg j hf _)

theorem hour_nonneg (hf : PositiveDensity f) (b : Angular) (γ : ℝ) (x : Velocity) :
    0 ≤ hour j b γ f x := integral_nonneg fun _ => diffusion_nonneg j hf _ _ _ _

def lifted (γ : ℝ) (f : Velocity → ℝ) (a : Event) :=
  Boltzmann.speed (before a)^γ * PowerWeight.Retained.cost j f a

theorem lift_rate (γ : ℝ) (b : Angular) (f : Velocity → ℝ) (a : Event) :
    full b 0 a * lifted j γ f a = full b γ a * PowerWeight.Retained.cost j f a := by
  rcases a with ⟨p,σ⟩
  by_cases h : Boltzmann.speed p = 0
  · simp [full,isotropic,h]
  rw [full_eq h,full_eq h,Real.rpow_zero,lifted,before]
  ring

theorem frame_eq (γ : ℝ) (f : Velocity → ℝ) (x : Velocity) (s : ℝ) (J : Spin) :
    lifted j γ f (emit (s,J,x)) = diffusion j γ f x s J := by
  unfold lifted diffusion
  congr 2
  change Boltzmann.speed (x,(draw x s J).1) = _
  rw [draw_partner,Boltzmann.speed,relative,partner,sub_sub_cancel,spoke_norm]

theorem decomposition (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ) :
    Integrable (hour j b γ f) ∧ (∫ x, hour j b γ f x) = PowerWeight.Retained.diss j b γ f ∧
      ∀ᵐ x, Integrable (Function.uncurry (diffusion j γ f x)) (Spatial.angular b) := by
  have hm : Measurable (lifted j γ f) := ((continuous_speed.measurable.comp
    measurable_fst).pow_const γ).mul (PowerWeight.Retained.measurable_cost j hf)
  have hi := (full b γ).pair.law_integrable.mp (PowerWeight.Retained.cost_integrable j hf hb hγ)
  have hj : Integrable (lifted j γ f) (full b 0).law :=
    (full b 0).pair.law_integrable.mpr (hi.congr
      (ae_of_all _ fun a => (lift_rate j γ b f a).symm))
  have hk : (∫ a, lifted j γ f a ∂(full b 0).law) = PowerWeight.Retained.diss j b γ f :=
    ((full b 0).pair.law_integral _).trans ((integral_congr_ae
      (ae_of_all _ (lift_rate j γ b f))).trans ((full b γ).pair.law_integral _).symm)
  have hp := (emit_preserving b).comp
    (measurePreserving_prodAssoc (angleMeasure b) (spinLaw 0) (volume : Measure Velocity))
  have he : (fun z => lifted j γ f (emit (z.1.1,z.1.2,z.2))) =ᵐ[(Spatial.angular b).prod (volume : Measure Velocity)]
      (fun z => diffusion j γ f z.2 z.1.1 z.1.2) := by
    exact ae_of_all _ fun z => frame_eq j γ f z.2 z.1.1 z.1.2
  have hn := (hp.integrable_comp_of_integrable hj).congr he
  have hl := (integral_congr_ae he).symm.trans
    ((integral_preserving hp hm.aestronglyMeasurable).trans hk)
  rw [integral_prod_symm _ hn] at hl
  exact ⟨hn.integral_prod_right,hl,hn.prod_left_ae⟩

end ScorePower
end FengWangKac.Boltzmann.Continuation.Viscosity
