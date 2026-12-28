import FengWangKac.BoltzmannSpreadMoment

/-! # Retaining a nonnegative part of the collision gain after the half-angle substitution -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Spread
open LongTime Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {z y : Velocity} {U : Frame} {X₀ : Spin} {κ η d₀ ρ : ℝ} {j₀ k₀ : ℕ}

def surplus (f : Velocity → ℝ) (v : Velocity) (d : ℝ) (p : Pair) :=
  max (f (v+p.2) - 2*d) 0 * f p.1

def incoming (f : Velocity → ℝ) (v : Velocity) (d s : ℝ) (x : Spin) :=
  surplus f v d (partner v x,recoil s x)

def retainedGain (f : Velocity → ℝ) (v : Velocity) (d s : ℝ) (x : Spin) :=
  surplus f v d (partner v x - kick s x,kick s x)

theorem surplus_meas (hf : Background f L) (v : Velocity) (d : ℝ) :
    Measurable (surplus f v d) := by
  have hc := hf.continuous
  unfold surplus
  fun_prop

theorem retained_nonneg (hf : Background f L) (v : Velocity) (d s : ℝ) (x : Spin) :
    0 ≤ retainedGain f v d s x := mul_nonneg (le_max_right _ _) (hf.nonneg _)

theorem surplus_le (hf : Background f L) (v : Velocity) (hd : 0 ≤ d) (p : Pair) :
    surplus f v d p ≤ f (v+p.2)*f p.1 :=
  mul_le_mul_of_nonneg_right (max_le (sub_le_self _ (by positivity)) (hf.nonneg _))
    (hf.nonneg _)

theorem incoming_int (hf : Background f L) (hγ : VerySoft γ) (v : Velocity)
    (hd : 0 ≤ d) (s : ℝ) : Integrable (incoming f v d s) (spinLaw γ) := by
  have hm : Measurable (incoming f v d s) :=
    (surplus_meas hf v d).comp (by fun_prop : Measurable
      (fun x : Spin => (partner v x,recoil s x)))
  refine (hf.moved_int hγ v s).mono' hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have hn : 0 ≤ incoming f v d s x := mul_nonneg (le_max_right _ _) (hf.nonneg _)
  exact (Real.norm_of_nonneg hn).trans_le (surplus_le hf v hd _)

theorem retained_int (hf : Background f L) (hγ : VerySoft γ) (v : Velocity)
    (hd : 0 ≤ d) (hs : FoldAngle s) :
    Integrable (retainedGain f v d s) (spinLaw γ) := by
  have hm : Measurable (retainedGain f v d s) :=
    (surplus_meas hf v d).comp (by fun_prop : Measurable
      (fun x : Spin => (partner v x-kick s x,kick s x)))
  refine (hf.output_int hγ hs.half_pos v).mono' hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  exact (Real.norm_of_nonneg (retained_nonneg hf v d s x)).trans_le (surplus_le hf v hd _)

theorem retained_eq (hf : Background f L) (hs : FoldAngle s) (γ d : ℝ) (v : Velocity) :
    (∫ x, retainedGain f v d s x ∂spinLaw γ) =
      gainFactor γ s * ∫ x, incoming f v d s x ∂spinLaw γ :=
  gain_formula hs.half_pos γ v (surplus_meas hf v d)

end Spread

end FengWangKac.Boltzmann
