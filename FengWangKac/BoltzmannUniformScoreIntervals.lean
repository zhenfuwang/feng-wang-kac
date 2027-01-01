import FengWangKac.BoltzmannUniformScoreMaximum
import FengWangKac.BoltzmannWeightedDissBudget

/-! # A uniform dissipation budget on every translated time interval -/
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

theorem subinterval (S : Scheme b γ f) (n : ℕ) (hs : 0 ≤ s) (hst : s ≤ t)
    (hk : ∀ r ≥ (0:ℝ), PowerWeight.charge j₀
      (2*PowerWeight.price j₀ (S.law n) (exponent γ n)) 3 (S.path n r) ≤ K) :
    info j₀ (S.path n t) + (∫ r in s..t, PolynomialLimit.dissipation j₀ S n r)/4 ≤
      info j₀ (S.path n s) + K*(t-s) := by
  let F := PolynomialLimit.dissipation j₀ S n
  have ht := hs.trans hst
  obtain ⟨_,_,_,_,_,hu⟩ := S.regular n t ht
  obtain ⟨_,_,_,_,hb,hν⟩ := S.angular n
  have hc : ContinuousOn F (Icc 0 t) := PolynomialLimit.dissipation_continuous j₀ S n ht
  have hi := Retained.comparison j₀ (J := fun y => (∫ r in (0:ℝ)..y, F r)/4 - K*y)
    hu hb (S.kinetic n) hν (S.gap n) (Scheme.square γ n) (fun y hy => hk y hy.1)
    (fun y hy => by
      simpa only [mul_one] using ((Center.primitive hc hy).div_const 4).sub
        ((hasDerivWithinAt_id y (Icc 0 t)).const_mul K))
    ⟨hs,hst⟩ (right_mem_Icc.mpr ht) hst
  have he := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hc.mono (Icc_subset_Icc_right hst)).intervalIntegrable_of_Icc hs)
    ((hc.mono (Icc_subset_Icc_left hs)).intervalIntegrable_of_Icc hst)
  change info j₀ (S.path n t) + (∫ r in s..t, F r)/4 ≤ _
  linarith only [hi,he]

theorem intervals (S : Scheme b γ f) (hb : PowerAngles b β ν₀ (π/2) l D) :
    ∃ K > (0:ℝ), ∀ n s t, 0 ≤ s → s ≤ t →
      (∫ r in s..t, PolynomialLimit.dissipation j₀ S n r) ≤ K*(1+(t-s)) := by
  obtain ⟨B,hB,h₁⟩ := uniform j₀ S hb
  obtain ⟨P,hP,h₂⟩ := bounded_charge j₀ S hb
  refine ⟨4*(B+P),by positivity,fun n s t hs hst => ?_⟩
  have he := subinterval j₀ S n hs hst (h₂ n)
  linarith only [he,h₁ n s hs,info_nonneg j₀ (S.path n t),hP,
    mul_nonneg hB.le (sub_nonneg.mpr hst)]

theorem limit_intervals (S : Scheme b γ f) (hb : PowerAngles b β ν₀ (π/2) l D) :
    ∃ K > (0:ℝ), ∀ φ s t, 0 ≤ s → s ≤ t →
      (∫⁻ r in Ioc s t, limitCost j₀ S φ r) ≤ ENNReal.ofReal (K*(1+(t-s))) := by
  obtain ⟨K,hK,h⟩ := intervals j₀ S hb
  refine ⟨K,hK,fun φ s t hs hst => (lintegral_liminf_le (μ := volume.restrict (Ioc s t))
    (truncated_meas j₀ S φ)).trans
    (liminf_le_of_frequently_le (Frequently.of_forall fun n => ?_))⟩
  have hi : IntegrableOn (PolynomialLimit.dissipation j₀ S (φ n)) (Ioc s t) :=
    (PolynomialLimit.dissipation_continuous j₀ S (φ n)
      (hs.trans hst)).integrableOn_Icc.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hs))
  have hn : 0 ≤ᵐ[volume.restrict (Ioc s t)] PolynomialLimit.dissipation j₀ S (φ n) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact PolynomialLimit.dissipation_nonneg j₀ S _ (hs.trans hr.1.le)
  have hh := ENNReal.ofReal_le_ofReal (h (φ n) s t hs hst)
  rw [intervalIntegral.integral_of_le hst,ofReal_integral_eq_lintegral_ofReal hi hn] at hh
  exact (lintegral_mono fun _ => indicator_le_self' (fun _ _ => zero_le _) _).trans hh

end UniformScore
end FengWangKac.Boltzmann.Continuation.Viscosity
