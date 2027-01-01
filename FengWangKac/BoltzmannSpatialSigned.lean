import FengWangKac.BoltzmannSpatialChange

/-! # Signed bound on one angle, uniform in its size -/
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
variable {e e' σ : Direction} {L₀ V W : Frame} {H₀ : Velocity → ℝ}
open Comparison

theorem correction_int_angle (hf : Profile f M δ) (hp : Probe r ψ)
    (hs : FoldAngle s) (hγ : VerySoft γ) (x : Velocity) :
    Integrable (correction γ ψ f x s) drive := by
  have hi := correction_cost hf hp hs hγ (R := 1) ⟨zero_lt_one,le_rfl⟩
    (q := 1) ⟨hf.exponent.2.le,le_rfl⟩ x
  have hm := (correction_meas hf.measurable hp γ x).comp
    ((measurable_const (a := s)).prodMk
      (measurable_id : Measurable (id : Spin × Velocity → Spin × Velocity)))
  change Measurable (fun z : Spin × Velocity => correction γ ψ f x s z) at hm
  exact (integrable_norm_iff hm.aestronglyMeasurable).mp hi.integrable

def relocate (h : Velocity) (z : Spin × Velocity) := (z.1,z.2+h)

theorem relocate_preserving (h : Velocity) : MeasurePreserving (relocate h) drive drive :=
  (MeasurePreserving.id (spinLaw 0)).prod (measurePreserving_add_right volume h)

theorem gap_identity (hf : Profile f M δ) (hr : 0 < r) (hh : ‖h‖ ≤ r)
    (hγ : VerySoft γ) (hs : FoldAngle s) (x : Velocity) :
    (∫ z, correction γ (LocalMass.gap r h) f x s z ∂drive) =
      ∫ z, shifted γ r s f x h z ∂drive := by
  let A := correction γ (cone r) f x s
  let G := correction γ (LocalMass.gap r h) f x s
  have hi : Integrable A drive := correction_int_angle hf (probe_cone hr) hs hγ x
  have hj : Integrable G drive := correction_int_angle hf (probe_gap hr hh) hs hγ x
  have hk := hi.sub hj
  have hp := relocate_preserving h
  calc
    _ = (∫ z, A z ∂drive) - ∫ z, A z - G z ∂drive := by
      rw [integral_sub hi hj,sub_sub_cancel]
    _ = (∫ z, A z ∂drive) - ∫ z, ((A-G) ∘ relocate h) z ∂drive := by
      exact congrArg ((∫ z, A z ∂drive) - ·)
        (integral_preserving hp hk.aestronglyMeasurable).symm
    _ = _ := by
      rw [← integral_sub hi (hp.integrable_comp_of_integrable hk)]
      refine integral_congr_ae (ae_of_all _ fun ⟨J,v⟩ => ?_)
      have ha : v+h+Boltzmann.kick s J-x-h = v+Boltzmann.kick s J-x := by abel
      have hb : v+h-x-h = v-x := by abel
      simp only [A,G,Function.comp_apply,Pi.sub_apply,relocate,shifted,correction,
        kernel,action,frozen,LocalMass.kick,LocalMass.gap,ha,hb]
      ring

/-- Cancellation is taken before the absolute value. This bound is useful
on the part of the angular measure where a first-angle bound is expensive. -/
theorem signed_bound (hf : Profile f M δ) (hr : r ∈ Ioc (0:ℝ) 1) (hh : ‖h‖ ≤ r)
    (hγ : VerySoft γ) (hs : FoldAngle s) (x : Velocity) :
    |∫ z, correction γ (LocalMass.gap r h) f x s z ∂drive| ≤
      2*allowance γ M δ r * size r := by
  rw [gap_identity hf hr.1 hh hγ hs]
  exact abs_integral_le_integral_abs.trans (shifted_cost hf hr hh hγ hs x).le

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
