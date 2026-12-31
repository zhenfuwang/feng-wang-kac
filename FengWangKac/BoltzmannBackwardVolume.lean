import FengWangKac.BoltzmannBackwardDual
import FengWangKac.BoltzmannPacketDilation

/-! # Volume scaling for the localized mass test -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Backward
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity Partial Partial.Smoothing
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix Relaxation
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}

open Packets

theorem probe_eq (hr : 0 < r) (ξ : Velocity) :
    probe ξ r = fun v => radialExp 0 (r⁻¹ • (v - ξ)) := by
  ext v
  simp only [probe,radialExp,pow_zero,one_mul,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr),inv_mul_eq_div,neg_div]

theorem volume_estimate (hr : 0 < r) (ξ : Velocity) :
    Expected volume (probe ξ r) (r^3 * radialMass 0) := by
  rw [probe_eq hr]
  refine ⟨((radialExp_integrable 0).comp_smul (inv_ne_zero hr.ne')).comp_sub_right ξ,?_⟩
  rw [integral_sub_right_eq_self (fun z : Velocity => radialExp 0 (r⁻¹ • z)) ξ,
    Measure.integral_comp_smul_of_nonneg volume (radialExp 0) _ (hR := (inv_pos.mpr hr).le),
    smul_eq_mul,radialMass]
  simp only [Velocity,finrank_euclideanSpace_fin,inv_pow,inv_inv,le_refl]

theorem average_bound (hr : 0 < r) (hf : Integrable f) (hM : 0 ≤ M)
    (hu : ∀ᵐ v, f v ≤ M) (ξ : Velocity) : average f ξ r ≤ M * (r^3 * radialMass 0) := by
  have hh := (volume_estimate hr ξ).scale hM
  refine (integral_mono_ae (average_int hr hf ξ) hh.integrable ?_).trans hh.le
  filter_upwards [hu] with v hv
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hv (probe_pos _ _ _).le

theorem mass_le (hf : PositiveDensity f) (hr : 0 < r) (hs : s ≤ r) (ξ : Velocity) :
    Morrey.mass ξ s f ≤ exp 1 * average f ξ r := by
  rw [average,← integral_const_mul]
  refine integral_mono (Morrey.local_expected hf ξ s).integrable
    ((average_int hr hf.integrable ξ).const_mul _) ?_
  intro v
  change Morrey.localPart ξ s f v ≤ exp 1 * (probe ξ r v * f v)
  rw [Morrey.localPart]
  by_cases hv : v ∈ Metric.closedBall ξ s
  · rw [indicator_of_mem hv]
    rw [Metric.mem_closedBall,dist_eq_norm] at hv
    have hi := probe_lower hr (hv.trans hs)
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)] at hi
    rw [← mul_assoc,mul_comm (exp 1)]
    exact le_mul_of_one_le_left (hf.pos v).le hi
  rw [indicator_of_notMem hv]
  exact mul_nonneg (exp_pos _).le (mul_nonneg (probe_pos _ _ _).le (hf.pos _).le)

end Continuation.Backward
end FengWangKac.Boltzmann
