import FengWangKac.BoltzmannScoreSobolevEnergy

/-! # Strong spatial integrability at the Sobolev exponent of the score estimate -/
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

def coefficient (ν₀ : ℝ) := constant (2+ν₀)^(2+ν₀) * (2:ℝ)^(2+ν₀)

theorem coefficient_nn (ν₀ : ℝ) : 0 ≤ coefficient ν₀ :=
  mul_nonneg (Real.rpow_nonneg (constant_nn _) _) (by positivity)

theorem bound (hf : LogSlice f c C a A L) (hn : 0 < ν₀) (hu : ν₀ < 1)
    (hB : 0 ≤ B) (hb : ∀ R : ℝ, 0 < R → ∀ v : Velocity, ‖fderiv ℝ (fluxCutoff R) v‖ ≤ B)
    (ht : Expected volume (ScorePower.target (order k) ν₀ f) K)
    (hm : Relaxation.moment (order k) f ≤ M) :
    Expected volume (fun v => (Relaxation.weight k f v)^(critical ν₀))
      ((coefficient ν₀ * (K + loadFactor k ν₀ B * M))^(critical ν₀)) := by
  have hg := weighted_c1 hf k (2+ν₀)
  have hp : 1 ≤ 2+ν₀ := by linarith
  have hq := critical_pos hu
  have hw : Expected volume (Relaxation.weight (order k) f) M :=
    ⟨Relaxation.weight_int hf (order_pos k),hm⟩
  have hh := (ht.add (hw.scale (loadFactor_nn k ν₀ hB))).scale
    (by positivity : 0 ≤ (2:ℝ)^(2+ν₀))
  have hi (n : ℕ) : Expected volume
      (fun v => ‖truncated n (weighted k (2+ν₀) f) v‖^((2+ν₀)*critical ν₀))
      ((coefficient ν₀ * (K + loadFactor k ν₀ B * M))^(critical ν₀)) := by
    rw [coefficient,mul_assoc]
    have he := hh.mono (((truncated_c1 hg n).continuous_fderiv le_rfl).norm.measurable.pow_const
      (2+ν₀)) (fun _ => Real.rpow_nonneg (norm_nonneg _) _) (energy hf hn hu hB hb k n)
    exact compact (truncated_c1 hg n) (truncated_compact _ _) hp hq (critical_eq hn hu) he.le
  have ha : Expected volume (fun v => ‖weighted k (2+ν₀) f v‖^((2+ν₀)*critical ν₀))
      ((coefficient ν₀ * (K + loadFactor k ν₀ B * M))^(critical ν₀)) := by
    refine expected_limit hi (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) ?_
    filter_upwards with v
    apply tendsto_const_nhds.congr'
    filter_upwards [truncated_eventually hg v] with n hn'
    rw [hn'.1]
  have hb' : Measurable bracket := by unfold bracket; fun_prop
  refine ha.mono (((hb'.pow_const k).mul hf.continuous.measurable).pow_const _)
    (fun _ => Real.rpow_nonneg (Relaxation.weight_nonneg hf.density _ _) _) fun v => ?_
  rw [Real.norm_of_nonneg (weighted_pos _ _ _ _).le,
    Real.rpow_mul (weighted_pos k (2+ν₀) f v).le]
  exact Real.rpow_le_rpow (Relaxation.weight_nonneg hf.density _ _)
    (between hf.density hp (by linarith) k v).1 hq.le

theorem spatial_integrable (hf : LogSlice f c C a A L) (hn : 0 < ν₀) (hu : ν₀ < 1)
    (k : ℕ) : Integrable (fun v => (Relaxation.weight k f v)^(critical ν₀)) := by
  obtain ⟨B,hB,hb⟩ := fluxCutoff_uniform
  exact (bound (k := k) hf hn hu hB hb ⟨target_int hf hn.le hu.le _,
    le_rfl⟩ le_rfl).integrable

end ScoreSobolev
end FengWangKac.Boltzmann.Continuation.Viscosity
