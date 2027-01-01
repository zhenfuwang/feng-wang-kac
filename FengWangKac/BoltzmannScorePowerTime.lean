import FengWangKac.BoltzmannScorePowerLower
import FengWangKac.BoltzmannScorePowerScheme

/-! # Time-uniform weighted score bounds for the physical solution -/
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

open PolynomialLimit WeightedEndpoint

theorem target_mono (hf : PositiveDensity f) (hj : k ≤ j) (ν₀ : ℝ) (x : Velocity) :
    target k ν₀ f x ≤ target j ν₀ f x :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (bracket_ge_one x) hj)
      (hf.pos x).le) (sq_nonneg _)) (Real.rpow_nonneg (norm_nonneg _) _)

theorem frequent (k : ℕ) (S : Scheme b γ f) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ ≤ 1) :
    ∃ R > (0:ℝ), ∀ φ t, 0 < t → limitCost (k+21) S φ t ≠ ⊤ →
      ∃ᶠ i in atTop, Expected volume (target k ν₀ (S.path (φ i) t)) (R*WeightedEndpoint.major k S φ t) := by
  obtain ⟨R,hR,hr⟩ := scheme (k+16) S hb hu
  refine ⟨R,hR,fun φ t ht hc => ?_⟩
  refine (cost_frequently (k+21) S ht hc).mono fun i hi => ?_
  obtain ⟨_,_,_,_,_,hf⟩ := S.slice (φ i) ht.le
  refine ((hr (φ i) t ht.le).mono (target_meas hf _ _) (target_nn hf.density _ _)
    (target_mono hf.density (by omega) _)).trans (mul_le_mul_of_nonneg_left ?_ hR.le)
  change 1+PolynomialLimit.dissipation (k+21) S (φ i) t ≤ 2+(limitCost (k+21) S φ t).toReal
  linarith only [hi]

def physical (k : ℕ) (ν₀ : ℝ) (u : ℝ → Velocity → ℝ) (r : ℝ) :=
  weakTarget k ν₀ (u r) (canonical (u r))

theorem physical_meas (h : S.Limit φ u) (k : ℕ) (ν₀ : ℝ) :
    Measurable (Function.uncurry (physical k ν₀ u)) := by
  have hc : Continuous (fun p : ℝ × Velocity => bracket p.2) := by unfold bracket; fun_prop
  exact (((hc.pow k).measurable.mul h.joint).mul ((point_score_meas h.joint).norm.pow_const _))

theorem physical_nn (h : S.Limit φ u) (ht : 0 ≤ t) (k : ℕ) (ν₀ : ℝ) (v : Velocity) :
    0 ≤ physical k ν₀ u t v := mul_nonneg (mul_nonneg (pow_nonneg (bracket_pos v).le _)
      ((h.density t ht).nonneg v)) (Real.rpow_nonneg (norm_nonneg _) _)

theorem slices (k : ℕ) (h : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ ≤ 1) :
    ∃ R > (0:ℝ), ∀ s t, 0 ≤ s → s ≤ t → ∀ᵐ r ∂volume.restrict (Ioc s t),
      Expected volume (physical k ν₀ u r) (R*WeightedEndpoint.major k S φ r) := by
  obtain ⟨R,hR,hr⟩ := frequent k S hb hu
  refine ⟨R,hR,fun s t hs hst => ?_⟩
  have he := ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_left hs)
    (le_refl (volume : Measure ℝ))) (finite_cost (k+21) S φ (hs.trans hst))
  filter_upwards [ae_restrict_mem measurableSet_Ioc,he] with r hrt hc
  have hp := hs.trans_lt hrt.1
  exact lower h hp.le hb.exponent.1 (h.canonical_slice hp.le) (hr φ r hp hc)

/-- On every interval, including intervals meeting potential singular times,
the weighted score of order 2 + nu has a bound linear in one plus the length. -/
theorem time (k : ℕ) (h : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ ≤ 1) :
    ∃ B > (0:ℝ), ∀ s t, 0 ≤ s → s ≤ t →
      Expected (volume.restrict (Ioc s t)) (fun r => ∫ v, physical k ν₀ u r v) (B*(1+(t-s))) := by
  obtain ⟨R,hR,hr⟩ := slices k h hb hu
  obtain ⟨K,hK,hk⟩ := UniformScore.major_intervals k S hb
  refine ⟨R*K,by positivity,fun s t hs hst => ?_⟩
  rw [mul_assoc]
  refine ((hk φ s t hs hst).scale hR.le).mono_ae
    (physical_meas h k ν₀).stronglyMeasurable.integral_prod_right'.measurable ?_
    ((hr s t hs hst).mono fun _ h' => h'.le)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hrt
  exact integral_nonneg (physical_nn h (hs.trans hrt.1.le) k ν₀)

end ScorePower
end FengWangKac.Boltzmann.Continuation.Viscosity
