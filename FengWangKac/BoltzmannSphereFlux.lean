import FengWangKac.BoltzmannCoerciveTheorem
import FengWangKac.BoltzmannHardSpheres

/-! # Hard sphere flux against tests of quadratic growth -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HardRelaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x y z x' y' z' U B' N P Q Y₀ η δ₀ μ₀ ξ ρ θ₀ h₀ k₀ : ℝ}
variable {u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁ : ℝ} {e : Event} {h : Velocity → ℝ}
variable {zv : Velocity} {seq : ℕ → Velocity → ℝ}
open Metric
variable {U₀ : Orthogonal} {T₀ T₁ T₂ : Velocity → Velocity} {w' v' z'v : Velocity}
variable {κ : Velocity → ℝ} {φ : ℕ → ℕ} {μ' : Measure Pair}
variable {scale : ℕ → ℝ} {seq' : ℕ → Velocity → ℝ}

abbrev sphereRate := full hardSphere 1

def flux (f : Velocity → ℝ) (e : Event) :=
  speed (before e) * (product f f (after e) - product f f (before e))

def tested (f ψ : Velocity → ℝ) (e : Event) := ψ (before e).1 * flux f e

theorem flux_meas (hm : Measurable f) : Measurable (flux f) := by
  have h : Measurable (product f f) :=
    (hm.comp measurable_fst).mul (hm.comp measurable_snd)
  exact (continuous_speed.measurable.comp measurable_fst).mul
    ((h.comp continuous_outgoing.measurable).sub (h.comp measurable_fst))

theorem flux_bound (hf : TwoGaussians f c C a A) (e : Event) :
    ‖flux f e‖ ≤ pairSize (before e) * (C^2 * pairBell a (before e)) := by
  have hp (p : Pair) : 0 ≤ product f f p := mul_nonneg (hf.pos _).le (hf.pos _).le
  rw [flux,norm_mul,Real.norm_of_nonneg (speed_nonneg _),Real.norm_eq_abs]
  apply mul_le_mul (speed_pair _) _ (abs_nonneg _) (pairSize_pos _).le
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (hp _)).trans (hf.outgoing_upper _),
    (sub_le_self _ (hp _)).trans (hf.pair_upper _)⟩

theorem tested_int (hf : TwoGaussians f c C a A) (hm : Measurable f)
    (h : QuadraticTest ψ K) : Integrable (tested f ψ) events := by
  refine (((gaussian_pair_power 2 hf.decay).const_mul (K*C^2)).comp_fst surface).mono'
    (((h.measurable.comp measurable_fst).comp measurable_fst).mul
      (flux_meas hm)).aestronglyMeasurable (ae_of_all _ fun e => ?_)
  rw [tested,norm_mul]
  have he := (h.bound (before e).1).trans
    (mul_le_mul_of_nonneg_left (pairSize_left _) h.nonneg)
  refine (mul_le_mul he (flux_bound hf e) (norm_nonneg _)
    (mul_nonneg h.nonneg (pairSize_pos _).le)).trans_eq ?_
  change _ = K*C^2 * (pairBell a (before e) * pairSize (before e)^2)
  ring

theorem flux_exchange (f : Velocity → ℝ) (e : Event) :
    flux f (exchange e) = flux f e := by
  simp only [flux,before_exchange,after_exchange,speed_swap,product_swap]

theorem flux_reverse (f : Velocity → ℝ) (e : Event) :
    flux f (reversal e) = -flux f e := by
  rw [flux,flux,before_reverse,after_reverse,
    show speed (after e) = speed (before e) from speed_outgoing _ _,← neg_sub, mul_neg]

end HardRelaxation

end FengWangKac.Boltzmann
