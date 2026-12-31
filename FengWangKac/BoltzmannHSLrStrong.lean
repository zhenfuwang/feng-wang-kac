import FengWangKac.BoltzmannHSLrTime

/-! # The untruncated collision equation for every viscosity limit -/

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


namespace Scheme.Limit
variable {S : Scheme b γ f} (h : S.Limit φ u)
include h

theorem evolution (ht : 0 ≤ t) (hd : ContDiff ℝ 2 ψ) (hK : Curvature ψ K)
    (hu : ∀ v, ‖ψ v‖ ≤ B) :
    (∫ v, ψ v * u t v) - (∫ v, ψ v * f v) =
      ∫ v, ψ v * ∫ r in Ioc 0 t, flux b γ (u r) v := by
  have hh := (h.weak ht hd hK).equation
  rw [(h.density t ht).law,(h.density 0 le_rfl).law,h.initial,intervalIntegral.integral_of_le ht]
    at hh
  have hi : Integrable (fun z : ℝ × Velocity => ψ z.2 * flux b γ (u z.1) z.2)
      ((volume.restrict (Ioc 0 t)).prod volume) :=
    (h.spacetime ht).bdd_mul (hd.continuous.measurable.comp measurable_snd).aestronglyMeasurable
      ⟨B,fun _ => hu _⟩
  rw [hh]
  have he := integral_integral_swap (μ := volume.restrict (Ioc 0 t)) (ν := volume)
    (f := fun r v => ψ v * flux b γ (u r) v) hi
  simp only [integral_const_mul] at he
  rw [← he]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact (h.test_flux hr.1.le hd hK hu).symm

/-- The identity holds at each fixed time in L¹. The integrand is the
unsymmetrized collision increment with the original angular law. -/
theorem mild (ht : 0 ≤ t) :
    u t =ᵐ[volume] fun v => f v + ∫ r in Ioc 0 t, flux b γ (u r) v := by
  have hf : Integrable f := h.initial ▸ (h.density 0 le_rfl).integrable
  have hi : Integrable (fun v => ∫ r in Ioc 0 t, flux b γ (u r) v) :=
    (h.spacetime ht).integral_prod_right
  refine ae_eq_of_integral_contDiff_smul_eq (h.density t ht).integrable.locallyIntegrable
    (hf.add'' hi).locallyIntegrable fun ψ hψ hc => ?_
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous hψ.continuous
  have hd : ContDiff ℝ 2 ψ := hψ.of_le (WithTop.coe_le_coe.mpr (show (2:ENat) ≤ ⊤ from le_top))
  have hh := (hd.fderiv_right (m := 1) (by norm_num)).continuous_fderiv le_rfl
  obtain ⟨K,hK⟩ := ((hc.fderiv ℝ).fderiv ℝ).exists_bound_of_continuous hh
  have hu := hψ.continuous.aestronglyMeasurable (μ := volume)
  simp only [smul_eq_mul,mul_add]
  rw [integral_add (hf.bdd_mul hu ⟨B,hB⟩) (hi.bdd_mul hu ⟨B,hB⟩),add_comm]
  exact sub_eq_iff_eq_add.mp (h.evolution ht hd hK hB)

theorem strong_input : StrongInput b γ f u :=
  ⟨h.fisher_solution,fun _ => h.flux_bound,fun _ ht _ => h.dual ht,fun _ => h.mild⟩

end Scheme.Limit

theorem global_strong_input (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hc : γ + ν₀ ≤ -2) :
    ∃ u, StrongInput b γ f u ∧ Relaxes u (equilibriumDensity f) := by
  obtain ⟨S⟩ := scheme_exists hf hb hγ hg hd hc
  obtain ⟨φ,u,h⟩ := S.limit_exists
  exact ⟨u,h.strong_input,h.relaxes hb⟩

end Continuation.Viscosity
end FengWangKac.Boltzmann
