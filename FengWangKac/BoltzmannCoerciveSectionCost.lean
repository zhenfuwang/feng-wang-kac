import FengWangKac.BoltzmannCoerciveFactor

/-! # Angularly integrated production as a nonnegative source on velocity pairs -/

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

def source (r : ℝ) (f : Velocity → ℝ) (p : Pair) :=
  ∫ σ, r^2 * cost f (p,σ) ∂surface

namespace Trial
variable (d : Trial c C a A g f r)
include d

theorem angular_int (p : Pair) :
    Integrable (fun σ => r^2 * cost f (p,σ)) surface := by
  apply Integrable.const_mul
  have hm : Measurable (fun σ => cost f (p,σ)) :=
    (cost_measurable d.meas).comp (measurable_const.prodMk measurable_id)
  refine (integrable_const (μ := surface) ((2*C^2*logCost c C A) *
    (pairBell a p * pairSize p^2))).mono' hm.aestronglyMeasurable (ae_of_all _ fun σ => ?_)
  change ‖cost f (p,σ)‖ ≤ _
  rw [Real.norm_of_nonneg (cost_nonneg d.law _)]
  exact cost_bound d.bounds d.law _

theorem source_nonneg (p : Pair) : 0 ≤ source r f p :=
  integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (cost_nonneg d.law _)

theorem source_expected : Expected volume (source r f) (r^2 * production f) := by
  have hi := d.prod_int.const_mul (r^2)
  exact ⟨hi.integral_prod_left,(integral_prod _ hi).symm.trans_le
    (integral_const_mul _ _).le⟩

end Trial

end HardRelaxation

end FengWangKac.Boltzmann
