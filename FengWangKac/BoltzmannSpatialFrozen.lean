import FengWangKac.BoltzmannSpatialAngular

/-! # Absolute convergence of the frozen translation and its first variation -/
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

abbrev frames (b : Angular) := (angleMeasure b).prod drive

theorem moment_spin (hf : Profile f M δ) (hγ : VerySoft γ) (x : Velocity) :
    Integrable (fun J : Spin => |J.1|^γ * (spinWeight J * f (partner x J))) (spinLaw 0) := by
  have hi := (powerLaw_expected.mp (hγ.translated x hf.measurable hf.nonneg hf.upper
    ⟨hf.integrable,hf.mass.le⟩)).integrable
  have hh := (Raw.volume_spoke 0).integrable_comp_of_integrable hi
  simpa only [Function.comp_def,spoke_norm,sq_abs,spinWeight,partner] using hh

theorem majorant (hf : Density f) (hp : Probe r ψ) (hs : FoldAngle s)
    (γ : ℝ) (x v : Velocity) (J : Spin) :
    |frozen γ ψ f x s (J,v)| ≤ 2/r * (s * (|J.1|^γ * (spinWeight J * f (partner x J)) * f v)) := by
  have hr := hp.radius
  have ht := hs.1
  have hv := hf.nonneg v
  have hx := hf.nonneg (partner x J)
  have hu := (change_abs hp hs x v J).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (spinWeight_abs J)
      ht.le) zero_le_two) hr.le)
  simp only [frozen,abs_mul,abs_of_nonneg (by positivity : 0 ≤ |J.1|^γ),
    abs_of_nonneg hv,abs_of_nonneg hx]
  exact (mul_le_mul_of_nonneg_left hu (by positivity :
    0 ≤ |J.1|^γ * f v * f (partner x J))).trans_eq (by ring)

theorem frozen_int (hf : Profile f M δ) (hp : Probe r ψ) (hb : FirstMoment b)
    (hγ : VerySoft γ) (x : Velocity) :
    Integrable (Function.uncurry (frozen γ ψ f x)) (frames b) := by
  have hi := (hb.first.mul_prod ((moment_spin hf hγ x).mul_prod hf.integrable)).const_mul (2/r)
  refine hi.mono' (integrands hf.measurable hp γ x).2.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (angleMeasure_range hb.folded)]
    with ⟨s,J,v⟩ hs
  exact (Real.norm_eq_abs _).trans_le (majorant hf.toDensity hp hs γ x v J)

theorem action_int (hf : Profile f M δ) (hp : Probe r ψ)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hc : ν₀ < 1) (hγ : VerySoft γ)
    (x : Velocity) : Integrable (Function.uncurry (action γ ψ f x)) (frames b) := by
  have he := integrated hf hp hb hγ (R := 1) ⟨zero_lt_one,le_rfl⟩ ⟨hf.exponent.2.le,le_rfl⟩ hc x
  have hi := from_abs (correction_meas hf.measurable hp γ x) he.integrable
  have hu := hi.add (frozen_int hf hp (firstMoment hb hc) hγ x)
  exact hu.congr (ae_of_all _ fun _ => sub_add_cancel _ _)

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
