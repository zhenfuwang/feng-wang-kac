import FengWangKac.BoltzmannHSUbiBounded
import FengWangKac.BoltzmannHSUtStrong
import FengWangKac.BoltzmannSliceBoundCriterion

/-! # Cancellation of the quadratic term above a moving density threshold -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {Z H : ℝ → ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}

def gate (M : ℝ) (f : Velocity → ℝ) (v : Velocity) := if M < f v then (1:ℝ) else 0

def excess (M : ℝ) (f : Velocity → ℝ) (v : Velocity) := max (f v-M) 0

theorem gate_meas (hf : Measurable f) (M : ℝ) : Measurable (gate M f) :=
  Measurable.ite (measurableSet_lt measurable_const hf) measurable_const measurable_const

theorem gate_mem (M : ℝ) (f : Velocity → ℝ) (v : Velocity) :
    gate M f v ∈ Icc (0:ℝ) 1 := by
  unfold gate
  split <;> simp

theorem gate_bound (M : ℝ) (f : Velocity → ℝ) (v : Velocity) : ‖gate M f v‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (gate_mem _ _ _).1]
  exact (gate_mem M f v).2

theorem exact_split (f : Velocity → ℝ) (M : ℝ) (v : Velocity) :
    gate M f v * (f v - M) = excess M f v := by
  unfold gate excess
  split
  · next h => rw [one_mul,max_eq_left (sub_nonneg.mpr h.le)]
  next h => rw [zero_mul,max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]

theorem excess_nn (M : ℝ) (f : Velocity → ℝ) (v : Velocity) :
    0 ≤ excess M f v := le_max_right _ _

theorem tangent (M L : ℝ) (f g : Velocity → ℝ) (v : Velocity) :
    excess M f v - excess L g v ≤ gate M f v * (f v-g v-(M-L)) := by
  rw [show f v-g v-(M-L) = (f v-M)-(g v-L) by ring,mul_sub,exact_split]
  have hh : gate M f v * (g v-L) ≤ excess L g v := by
    unfold gate
    split
    · rw [one_mul]; exact le_max_left _ _
    rw [zero_mul]; exact le_max_right _ _
  exact sub_le_sub_left hh _

theorem excess_int (hf : Density f) (hM : 0 ≤ M) :
    Integrable (excess M f) := by
  have hm := hf.measurable
  refine hf.integrable.mono' (by unfold excess; fun_prop) (ae_of_all _ fun v => ?_)
  rw [Real.norm_of_nonneg (excess_nn _ _ _)]
  exact max_le (sub_le_self _ hM) (hf.nonneg _)

theorem gate_int (hf : Density f) (hM : 0 < M) : Integrable (gate M f) := by
  refine (hf.integrable.div_const M).mono' (gate_meas hf.measurable M).aestronglyMeasurable
    (ae_of_all _ fun v => ?_)
  rw [Real.norm_of_nonneg (gate_mem _ _ _).1]
  unfold gate
  split
  · next h => exact (one_le_div hM).mpr h.le
  exact div_nonneg (hf.nonneg v) hM.le

def incoming (M : ℝ) (f : Velocity → ℝ) (e : Event) :=
  gate M f (before e).1 * f (before e).2

def outgoingMass (M : ℝ) (f : Velocity → ℝ) (e : Event) :=
  gate M f (before e).1 * f (after e).2

def tested (M : ℝ) (f : Velocity → ℝ) (e : Event) :=
  gate M f (before e).1 * difference f e

theorem reverse (hf : Density f) (M : ℝ) (e : Event) :
    tested M f e + tested M f (reversal e) ≤
      M * ((outgoingMass M f e - incoming M f e) +
        (outgoingMass M f (reversal e) - incoming M f (reversal e))) := by
  simp only [tested,difference,incoming,outgoingMass,before_reverse,after_reverse,product]
  generalize (before e).1 = v
  generalize (before e).2 = w
  generalize (after e).1 = v'
  generalize (after e).2 = w'
  have h₁ := hf.nonneg w
  have h₂ := hf.nonneg w'
  unfold gate
  split <;> split
  · exact le_of_eq (by ring)
  · next h h' =>
      linarith only [mul_le_mul_of_nonneg_right (le_of_not_gt h') h₂,
        mul_le_mul_of_nonneg_right h.le h₁]
  · next h h' =>
      linarith only [mul_le_mul_of_nonneg_right (le_of_not_gt h) h₁,
        mul_le_mul_of_nonneg_right h'.le h₂]
  simp

theorem integrate_reverse (hf : Density f) (hi : Integrable (difference f) W.law)
    (ho : Integrable (outgoingMass M f) W.law) (hn : Integrable (incoming M f) W.law) :
    (∫ v, gate M f v * Q W f f v) ≤ M * ((∫ e, outgoingMass M f e ∂W.law) -
      ∫ e, incoming M f e ∂W.law) := by
  have ht : Integrable (tested M f) W.law := hi.bdd_mul
    ((gate_meas hf.measurable M).comp measurable_fst.fst).aestronglyMeasurable
    ⟨1,fun _ => gate_bound _ _ _⟩
  have hu := ho.sub hn
  have h₁ := W.reverse_preserving.integrable_comp_of_integrable ht
  have h₂ := W.reverse_preserving.integrable_comp_of_integrable hu
  have hh := integral_mono (ht.add h₁) ((hu.add h₂).const_mul M) (reverse hf M)
  rw [integral_add' ht h₁,integral_const_mul,integral_add' hu h₂] at hh
  simp only [Function.comp_apply] at hh
  rw [W.reverse_preserving.integral_comp',W.reverse_preserving.integral_comp',
    integral_sub' ho hn] at hh
  rw [collision_test hi (gate_meas hf.measurable M) (gate_bound M f)]
  apply le_trans (W.pair.law_integral (tested M f)).symm.le
  change (∫ e, tested M f e ∂W.law) ≤ _
  linarith only [hh]

end Superlevel
end FengWangKac.Boltzmann.Continuation.Viscosity
