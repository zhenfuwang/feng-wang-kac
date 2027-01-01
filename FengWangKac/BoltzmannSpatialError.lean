import FengWangKac.BoltzmannSpatialTranslation

/-! # A signed commutator for a translated probe -/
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

def action (γ : ℝ) (ψ f : Velocity → ℝ) (x : Velocity) (s : ℝ) (z : Spin × Velocity) :=
  |z.1.1|^γ * f z.2 * f (partner z.2 z.1) * LocalMass.kick ψ x z.2 (Boltzmann.kick s z.1)

def frozen (γ : ℝ) (ψ f : Velocity → ℝ) (x : Velocity) (s : ℝ) (z : Spin × Velocity) :=
  |z.1.1|^γ * f z.2 * f (partner x z.1) * LocalMass.kick ψ x z.2 (Boltzmann.kick s z.1)

def correction (γ : ℝ) (ψ f : Velocity → ℝ) (x : Velocity) (s : ℝ) (z : Spin × Velocity) :=
  action γ ψ f x s z - frozen γ ψ f x s z

abbrev drive := (spinLaw 0).prod (volume : Measure Velocity)

theorem integrands (hf : Measurable f) (hp : Probe r ψ) (γ : ℝ) (x : Velocity) :
    Measurable (Function.uncurry (action γ ψ f x)) ∧
    Measurable (Function.uncurry (frozen γ ψ f x)) := by
  have h₀ : Measurable (fun z : ℝ × Spin × Velocity => |z.2.1.1|^γ * f z.2.2) :=
    (measurable_snd.fst.fst.abs.pow_const _).mul (hf.comp measurable_snd.snd)
  have h₁ : Continuous (fun z : ℝ × Spin × Velocity =>
      LocalMass.kick ψ x z.2.2 (Boltzmann.kick z.1 z.2.1)) := by
    have hc := hp.cont
    unfold LocalMass.kick
    fun_prop
  exact ⟨(h₀.mul (hf.comp (continuous_partner continuous_snd.snd
    continuous_snd.fst).measurable)).mul h₁.measurable,
    (h₀.mul (hf.comp (continuous_partner continuous_const
      continuous_snd.fst).measurable)).mul h₁.measurable⟩

theorem correction_meas (hf : Measurable f) (hp : Probe r ψ) (γ : ℝ) (x : Velocity) :
    Measurable (Function.uncurry (correction γ ψ f x)) :=
  (integrands hf hp γ x).1.sub (integrands hf hp γ x).2

theorem identity (hf : Density f) (γ s : ℝ) (ψ : Velocity → ℝ) (x v : Velocity) (J : Spin) :
    |correction γ ψ f x s (J,v)| = f v * error γ s ψ f x (J,v) := by
  simp only [correction,action,frozen,error,← sub_mul,← mul_sub,abs_mul,
    abs_of_nonneg (hf.nonneg v),abs_of_nonneg (by positivity : 0 ≤ |J.1|^γ)]
  ring

theorem correction_cost (hf : Profile f M δ) (hp : Probe r ψ) (hs : FoldAngle s)
    (hγ : VerySoft γ) (hR : R ∈ Ioc (0:ℝ) 1) (hq : q ∈ Icc δ 1) (x : Velocity) :
    Expected drive (fun z => |correction γ ψ f x s z|) (2*M*size r * rate γ M δ q R r s) := by
  have he := glide_both (tax_cost hf hp.radius hs hγ hR.1 x q) s
  refine ((he.scale hf.pos.le).mono_ae
    ((correction_meas hf.measurable hp γ x).comp
      (measurable_const.prodMk measurable_id)).abs
    (ae_of_all _ fun _ => abs_nonneg _) ?_).trans (le_of_eq (by ring))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (spinLaw_pos 0)] with ⟨J,v⟩ hJ
  change 0 < J.1 at hJ
  change |correction γ ψ f x s (J,v)| ≤ _
  rw [identity hf.toDensity]
  exact mul_le_mul (hf.upper _) (two_sides hf hp hs hγ hR hq (abs_pos.mpr hJ.ne') _ _)
    error_nn hf.pos.le

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
