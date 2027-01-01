import FengWangKac.BoltzmannScoreSobolevBound

/-! # The critical Sobolev norm on every slice with finite lower dissipation cost -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace ScoreSobolev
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
open ScorePower
open scoped NNReal

open PolynomialLimit WeightedEndpoint

theorem limit (k : ℕ) (h : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1) :
    ∃ F > (0:ℝ), ∀ t > 0, limitCost (order k+21) S φ t ≠ ⊤ →
      Expected volume (fun v => (Relaxation.weight k (u t) v)^(critical ν₀))
        ((F * WeightedEndpoint.major (order k) S φ t)^(critical ν₀)) := by
  have hn := hb.exponent.1
  have hq := critical_pos hu
  obtain ⟨B,hB,hB'⟩ := fluxCutoff_uniform
  obtain ⟨M,hM,hm⟩ := S.moments (order k)
  obtain ⟨R,hR,hr⟩ := ScorePower.frequent (order k) S hb hu.le
  have hc := coefficient_nn ν₀
  have hp := loadFactor_nn k ν₀ hB
  refine ⟨1 + coefficient ν₀ * (R + loadFactor k ν₀ B * M),by positivity,?_⟩
  intro t ht ht'
  have hi (n : ℕ) : Integrable (fun v => (Relaxation.weight k (S.path (φ n) t) v)^(critical ν₀)) := by
    obtain ⟨_,_,_,_,_,hf⟩ := S.slice (φ n) ht.le
    exact spatial_integrable hf hn hu k
  refine expected_frequently hi (fun _ => ae_of_all _ fun _ =>
    Real.rpow_nonneg (Relaxation.weight_nonneg (S.positive _ ht.le) _ _) _) ?_
      ((hr φ t ht ht').mono fun n he => ?_)
  · filter_upwards [h.pointwise t ht.le] with v hv
    exact (hv.const_mul (bracket v^k)).rpow_const (Or.inr hq.le)
  obtain ⟨_,_,_,_,_,hf⟩ := S.slice (φ n) ht.le
  have hm' : 1 ≤ WeightedEndpoint.major (order k) S φ t := by
    unfold WeightedEndpoint.major
    linarith only [ENNReal.toReal_nonneg (a := limitCost (order k+21) S φ t)]
  have hx := (major_pos (order k) S φ t)
  refine (bound hf hn hu hB hB' he (hm (φ n) t ht.le)).le.trans
    (Real.rpow_le_rpow (by positivity) ?_ hq.le)
  linarith only [hx,mul_le_mul_of_nonneg_left hm'
    (mul_nonneg hc (mul_nonneg hp hM.le))]

end ScoreSobolev
end FengWangKac.Boltzmann.Continuation.Viscosity
