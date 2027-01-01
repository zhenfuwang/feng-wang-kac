import FengWangKac.BoltzmannScorePowerAggregate
import FengWangKac.BoltzmannScorePowerCompare

/-! # Local integrability on arcs and the alternative of a large score difference -/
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

theorem target_cont (hf : LogSlice f c C a A L) (hn : 0 ≤ ν₀) (k : ℕ) :
    Continuous (target k ν₀ f) := by
  have hb : Continuous bracket := by unfold bracket; fun_prop
  have hm := mag_cont hf
  exact (((hb.pow k).mul hf.continuous).mul (hm.pow 2)).mul
    (hm.rpow_const (fun _ => Or.inr hn))

theorem received_on_arc (hf : LogSlice f c C a A L) (hn : 0 ≤ ν₀) (hT : 0 < T)
    (k : ℕ) (x : Velocity) (J : Spin) (a' b' : ℝ) :
    IntegrableOn (fun s => received k ν₀ T f x s J) (Ioc a' b') := by
  have hm : Continuous (fun s : ℝ => (x,s,J)) := by fun_prop
  have he := (received_meas hf k ν₀ T).comp hm.measurable
  simp only [Function.comp_def] at he
  have hc : Continuous (fun s => x+kick s J) := by fun_prop
  have hb : Continuous (fun s => target k ν₀ f (x+kick s J) *
      magnitude f (x+kick s J) / (2*T)) :=
    (((target_cont hf hn k).comp hc).mul ((mag_cont hf).comp hc)).div_const _
  refine (hb.integrableOn_Icc.mono_set (Ioc_subset_Icc_self (a := a') (b := b'))).mono'
    he.aestronglyMeasurable (ae_of_all _ fun s => ?_)
  rw [Real.norm_of_nonneg (received_nn hf.density hT _ _ _ _ _)]
  have h₀ := div_nonneg (mul_nonneg (target_nn hf.density k ν₀ (x+kick s J))
    (show 0 ≤ magnitude f (x+kick s J) from norm_nonneg _)) (by positivity : 0 ≤ 2*T)
  rw [received,cost]
  split
  · rw [invoice]
    by_cases hs : s ∈ Ioc 0 (duration T f (x+kick s J))
    · rw [indicator_of_mem hs,duration,div_div_eq_mul_div]
    · rw [indicator_of_notMem hs]
      exact h₀
  exact h₀

theorem separated (h : ¬ (magnitude f x ≤ 2 * magnitude f (x+kick s J) ∧
    magnitude f (x+kick s J) ≤ 2 * magnitude f x)) :
    magnitude f x ^ 2 ≤ 4 * defect f x s J := by
  let v := logGradient f x
  let w := logGradient f (x+kick s J)
  have hl : ‖v‖ ≤ 2*‖v-w‖ := by
    by_contra! hh
    apply h
    change ‖v‖ ≤ 2*‖w‖ ∧ ‖w‖ ≤ 2*‖v‖
    have he := norm_sub_norm_le w v
    rw [norm_sub_rev] at he
    constructor <;> linarith only [hh,norm_sub_norm_le v w,he,norm_nonneg v]
  change ‖v‖^2 ≤ 4 * ‖v-w‖^2
  exact (pow_le_pow_left₀ (norm_nonneg v) hl 2).trans (by ring_nf; exact le_rfl)

end ScorePower
end FengWangKac.Boltzmann.Continuation.Viscosity
