import FengWangKac.BoltzmannUniformScoreEndpoint

/-! # All-time endpoint estimates with uniformly bounded local time integrals -/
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
variable {d₀ c₀ C₀ a₀ A₀ L₁ X₀ R₀ ρ₀ α₁ β₁ : ℝ} {ξ ζ : Velocity} {j₀ : ℕ}

open Fisher.PowerWeight PolynomialLimit
variable (j₀ : ℕ)
open Fisher.LocalCap.Nested.Endpoint.Polynomial WeightedEndpoint

theorem major_intervals (S : Scheme b γ f) (hb : PowerAngles b β ν₀ (π/2) l D) :
    ∃ B > (0:ℝ), ∀ φ s t, 0 ≤ s → s ≤ t →
      Expected (volume.restrict (Ioc s t)) (WeightedEndpoint.major j₀ S φ) (B*(1+(t-s))) := by
  obtain ⟨K,hK,h⟩ := limit_intervals (j₀+21) S hb
  refine ⟨2+K,by positivity,fun φ s t hs hst => ?_⟩
  have hp := sub_nonneg.mpr hst
  have ha : Expected (volume.restrict (Ioc s t)) (fun _ => 2) (2*(t-s)) := by
    refine ⟨integrableOn_const measure_Ioc_lt_top.ne,?_⟩
    rw [setIntegral_const,Real.volume_real_Ioc_of_le hst,smul_eq_mul,mul_comm]
  have hb' : Expected (volume.restrict (Ioc s t)) (fun r => (limitCost (j₀+21) S φ r).toReal)
      (K*(1+(t-s))) := expected_extended (limit_meas _ _ _).ennreal_toReal
    (fun _ => ENNReal.toReal_nonneg) (by positivity)
    ((lintegral_mono fun _ => ENNReal.ofReal_toReal_le).trans (h φ s t hs hst))
  exact (ha.add hb').trans (by linarith)

/-- A single envelope serves all velocity centers and both endpoint potentials on
the whole half-line. Its integral on each interval of length one is bounded. -/
theorem joint (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) (hu : ν₀ < 1) :
    ∃ B > (0:ℝ), ∃ H : ℝ → ℝ, Measurable H ∧ (∀ t, 0 < H t) ∧
      (∀ s t, 0 ≤ s → s ≤ t → Expected (volume.restrict (Ioc s t)) H (B*(1+(t-s)))) ∧
      ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ x,
        Expected volume (WeightedEndpoint.gradientCost j₀ (canonical (u t)) x ν₀) (H t) ∧
        Expected volume (potential j₀ (u t) x (2+ν₀)) (H t) := by
  obtain ⟨R,hR,hr⟩ := all_bounds j₀ hl hb hu
  obtain ⟨K,hK,hk⟩ := major_intervals j₀ S hb
  refine ⟨R*K,by positivity,fun t => R*WeightedEndpoint.major j₀ S φ t,
    (major_measurable _ _ _).const_mul _,fun t => mul_pos hR (major_pos _ _ _ _),?_,?_⟩
  · intro s t hs hst
    have hi := hk φ s t hs hst
    refine ⟨hi.integrable.const_mul _,?_⟩
    rw [integral_const_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left hi.2 hR.le
  have hh (m : ℕ) : ∀ᵐ t ∂volume, t ∈ Ioc (0:ℝ) m → limitCost (j₀+21) S φ t ≠ ⊤ :=
    (ae_restrict_iff' measurableSet_Ioc).mp (finite_cost _ S φ (Nat.cast_nonneg m))
  filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae (ae_all_iff.mpr hh)]
    with t ht hh'
  obtain ⟨m,hm⟩ := exists_nat_ge t
  exact hr t ht (hh' m ⟨ht,hm⟩)

end UniformScore
end FengWangKac.Boltzmann.Continuation.Viscosity
