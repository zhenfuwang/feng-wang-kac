import FengWangKac.BoltzmannUniformScoreSquare
import FengWangKac.BoltzmannSpatialDamping
import FengWangKac.BoltzmannCenterCost

/-! # Fiber decomposition of the center Fisher dissipation -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace UniformScore
open LocalMass LocalMass.Interior LocalMass.Interior.Bootstrap
open LocalMass.Interior.Bootstrap.Flow
open Appendix.ClassicalUpgrade hiding sample
open EndpointStrip
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y : ℝ}
variable {j k : ℕ} {H N Z G E P Q p q θ ξ α₀ β₀ δ₀ : ℝ}
variable {h y z x₁ v₁ w₁ : Velocity} {J J' : Spin} {ψ χ : Velocity → ℝ}
variable {F : Spin × Velocity → ℝ} {U : Velocity → ℝ} {A₀ : Spin → ℝ}
variable {e e' σ : Direction} {L₀ V W : Frame} {H₀ : Velocity → ℝ}
open Fisher Fisher.LocalCap Appendix.Regularized Appendix.Regularized.Transport
open Spatial
open Spatial (core)
variable {d₀ c₀ C₀ a₀ A₀ L₁ X₀ R₀ ρ₀ α₁ β₁ : ℝ} {ξ ζ : Velocity} {j₀ : ℕ}

def diffusion (γ : ℝ) (f : Velocity → ℝ) (x : Velocity) (s : ℝ) (J : Spin) :=
  |J.1|^γ * ((product f f (x,partner x J) +
     product f f (Raw.jolt x s J,Raw.mate x s J))/4 * ‖change f x s J‖^2)

def hour (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (x : Velocity) :=
  ∫ z, diffusion γ f x z.1 z.2 ∂Spatial.angular b

theorem diffusion_nonneg (hf : PositiveDensity f) (γ : ℝ) (x : Velocity) (s : ℝ) (J : Spin) :
    0 ≤ diffusion γ f x s J :=
  mul_nonneg (by positivity) (mul_nonneg
    (div_nonneg (add_pos (product_pos hf _) (product_pos hf _)).le (by norm_num)) (sq_nonneg _))

theorem hour_nonneg (hf : PositiveDensity f) (b : Angular) (γ : ℝ) (x : Velocity) :
    0 ≤ hour b γ f x := integral_nonneg fun _ => diffusion_nonneg hf _ _ _ _

def lifted (γ : ℝ) (f : Velocity → ℝ) (a : Event) :=
  speed (before a)^γ * Center.cost f a

theorem lift_rate (γ : ℝ) (b : Angular) (f : Velocity → ℝ) (a : Event) :
    full b 0 a * lifted γ f a = full b γ a * Center.cost f a := by
  rcases a with ⟨p,σ⟩
  by_cases h : speed p = 0
  · simp [full,isotropic,h]
  rw [full_eq h,full_eq h,Real.rpow_zero,lifted,before]
  ring

theorem frame_eq (γ : ℝ) (f : Velocity → ℝ) (x : Velocity) (s : ℝ) (hJ : 0 < J.1) :
    lifted γ f (emit (s,J,x)) = diffusion γ f x s J := by
  let p := (x,(draw x s J).1)
  let q := outgoing p (draw x s J).2
  change speed p^γ * ((product f f p + product f f q)/4 *
    ‖Fisher.parallel f p - Fisher.parallel f q‖^2) = _
  unfold q p
  rw [draw_outgoing x s hJ,draw_partner]
  rw [speed,relative,partner,sub_sub_cancel,spoke_norm]
  rfl

theorem decomposition (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ) :
    Integrable (hour b γ f) ∧ (∫ x, hour b γ f x) = Center.diss b γ f ∧
      ∀ᵐ x, Integrable (Function.uncurry (diffusion γ f x)) (Spatial.angular b) := by
  have hm : Measurable (lifted γ f) := ((continuous_speed.measurable.comp
    measurable_fst).pow_const γ).mul (Center.measurable_cost hf)
  have hi := (full b γ).pair.law_integrable.mp (Center.cost_integrable hf hb hγ)
  have hj : Integrable (lifted γ f) (full b 0).law :=
    (full b 0).pair.law_integrable.mpr (hi.congr
      (ae_of_all _ fun a => (lift_rate γ b f a).symm))
  have hk : (∫ a, lifted γ f a ∂(full b 0).law) = Center.diss b γ f :=
    ((full b 0).pair.law_integral _).trans ((integral_congr_ae
      (ae_of_all _ (lift_rate γ b f))).trans ((full b γ).pair.law_integral _).symm)
  have hp := (emit_preserving b).comp
    (measurePreserving_prodAssoc (angleMeasure b) (spinLaw 0) (volume : Measure Velocity))
  have he : (fun z => lifted γ f (emit (z.1.1,z.1.2,z.2))) =ᵐ[(Spatial.angular b).prod (volume : Measure Velocity)]
      (fun z => diffusion γ f z.2 z.1.1 z.1.2) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (Measure.quasiMeasurePreserving_snd.ae (spinLaw_pos 0))] with z hz
    exact frame_eq γ f z.2 z.1.1 hz
  have hn := (hp.integrable_comp_of_integrable hj).congr he
  have hl := (integral_congr_ae he).symm.trans
    ((integral_preserving hp hm.aestronglyMeasurable).trans hk)
  rw [integral_prod_symm _ hn] at hl
  exact ⟨hn.integral_prod_right,hl,hn.prod_left_ae⟩

end UniformScore
end FengWangKac.Boltzmann.Continuation.Viscosity
