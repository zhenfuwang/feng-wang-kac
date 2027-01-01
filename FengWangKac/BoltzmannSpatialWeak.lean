import FengWangKac.BoltzmannSpatialEvent

/-! # Exact weak evolution with an arbitrary bounded density representative -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Spatial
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

theorem test (hf : Profile f M δ) (hp : Probe r ψ)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hc : ν₀ < 1) (hγ : VerySoft γ)
    (hg : g =ᵐ[volume] f) (hi : Integrable (Viscosity.difference g) (full b γ).law)
    (x : Velocity) :
    sample ψ (flux b γ g) x = ∫ z, action γ ψ f x z.1 z.2 ∂frames b := by
  let W := full b γ
  let F := fun p q : Pair => ψ (p.1-x)*(product g g q-product g g p)
  have hh : ∀ᵐ a ∂events, product g g (before a) = product f f (before a) :=
    Measure.quasiMeasurePreserving_fst.ae (product_ae hg)
  have he : (fun a => work ψ g x (before a) (after a)) =ᵐ[W.law]
      fun a => work ψ f x (before a) (after a) := by
    filter_upwards [(show W.law ≪ events from withDensity_absolutelyContinuous _ _).ae_le hh]
      with a ha
    rw [work,work,ha]
  have hm : Measurable (fun v => ψ (v-x)) := hp.cont.measurable.comp
    (measurable_id.sub measurable_const)
  have hu (v) : ‖ψ (v-x)‖ ≤ 1 := (Real.norm_eq_abs _).trans_le (hp.bound _)
  have ha : Measurable (fun a : Event => ψ ((before a).1-x)) := hm.comp measurable_fst.fst
  have hF : Integrable (fun a => F (before a) (after a)) W.law :=
    hi.bdd_mul ha.aestronglyMeasurable ⟨1,fun _ => hu _⟩
  obtain ⟨hH,hh'⟩ := work_formula hf hp hb hc hγ x
  have hG : Integrable (fun a => work ψ g x (before a) (after a)) W.law := hH.congr he.symm
  have h₁ : (∫ a, F (before a) (after a) ∂W.law) =
      ∫ a, W a * F (before a) (after a) ∂events := W.pair.law_integral _
  rw [sample,flux_eq,collision_test hi hm hu]
  exact h₁.symm.trans ((balance hF hG (fun p q => by unfold F work; ring)).trans
    ((integral_congr_ae he).trans hh'))

def motion (γ : ℝ) (ψ f : Velocity → ℝ) (x : Velocity) (s : ℝ) (J : Spin) :=
  |J.1|^γ * f (partner x J) * (sample ψ f (x-Boltzmann.kick s J)-sample ψ f x)

theorem motion_formula (hf : Density f) (hp : Probe r ψ) (γ : ℝ) (x : Velocity)
    (s : ℝ) (J : Spin) :
    (∫ v, frozen γ ψ f x s (J,v)) = motion γ ψ f x s J := by
  rw [motion,← kick_integral hp hf,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [frozen]
  ring

abbrev angular (b : Angular) := (angleMeasure b).prod (spinLaw 0)

theorem main_term (hf : Profile f M δ) (hp : Probe r ψ) (hb : FirstMoment b)
    (hγ : VerySoft γ) (x : Velocity) :
    Integrable (Function.uncurry (motion γ ψ f x)) (angular b) ∧
    (∫ z, frozen γ ψ f x z.1 z.2 ∂frames b) =
      ∫ z, motion γ ψ f x z.1 z.2 ∂angular b := by
  have he := measurePreserving_prodAssoc (angleMeasure b) (spinLaw 0) (volume : Measure Velocity)
  have hi := frozen_int hf hp hb hγ x
  have hj : Integrable (fun z : (ℝ × Spin) × Velocity => frozen γ ψ f x z.1.1 (z.1.2,z.2))
      ((angular b).prod volume) := he.integrable_comp_of_integrable hi
  have hh : (∫ z : (ℝ × Spin) × Velocity, frozen γ ψ f x z.1.1 (z.1.2,z.2)
      ∂(angular b).prod volume) = ∫ z, frozen γ ψ f x z.1 z.2 ∂frames b :=
    integral_preserving he hi.aestronglyMeasurable
  have hw := hj.integral_prod_left
  rw [integral_prod _ hj] at hh
  simp_rw [motion_formula hf.toDensity hp] at hw hh
  exact ⟨hw,hh.symm⟩

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
