import FengWangKac.BoltzmannMeanSquare
import FengWangKac.BoltzmannSparseStatistic

/-! # Normalized shell projections and the price of restricting to dense configurations -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {Z Y : Configuration n → ℝ}
variable {β : Fin n → Fin n → Configuration n → ℝ}
variable {B₀ : ℝ}
open Sums

def scaledProjection (W : Rate) (f : Velocity → ℝ) (ρ : ℝ) (v : Velocity) :=
  (ρ^2)⁻¹ * projection W f v

theorem scaledProjection_mean (hr : 0 < ρ) (W : Rate) (f : Velocity → ℝ)
    (V : Configuration n) :
    sampleMean (projection W f) V = ρ^2 * sampleMean (scaledProjection W f ρ) V := by
  unfold sampleMean sampleSum scaledProjection
  rw [← Finset.mul_sum,mul_left_comm (ρ^2),mul_inv_cancel_left₀ (by positivity)]

theorem SoftPart.projection_square_of_input (h : SoftPart b γ W K) (hs : BelowSpeed W ρ)
    (hf : ShellInput W b f a m L) (hr : 0 < ρ) (hu : ρ ≤ 1)
    (hn : 0 < n) (hF : EntropyPair F (tensorDensity f)) :
    Expected (ParticleFisher.law F)
      (fun V => sampleMean (scaledProjection W f ρ) V ^ 2)
      (meanCost (projectionFactor a m L b.betaTwo) * entropyScale F f) := by
  refine empirical_square hn hf.density hF
    (measurable_const.mul (measurable_projection hf.density hf.continuous.measurable W)) ?_ ?_
  · simp only [scaledProjection,integral_const_mul,h.projection_center_of_input hf,mul_zero]
  intro v
  rw [scaledProjection,abs_mul,abs_of_pos (by positivity : 0 < (ρ^2)⁻¹),
    inv_mul_le_iff₀ (sq_pos_of_pos hr),mul_comm (ρ^2)]
  exact h.projection_near_of_input hs hf hr hu v

theorem crowd_projection (hr : 0 < r) (W : Rate) (f : Velocity → ℝ)
    (V : Configuration n) :
    |crowdWeight (r^4) (r^10) V * sampleMean (projection W f) V| ≤
      r^3 * (sampleMean (scaledProjection W f (r^4)) V ^ 2 +
        (crowded (r^4) (r^10)).indicator (ballMass (r^4)) V) := by
  by_cases hv : V ∈ crowded (r^4) (r^10)
  · have hh : r^10 ≤ ballMass (r^4) V := hv
    rw [abs_mul,abs_of_nonneg (show 0 ≤ crowdWeight _ _ _ from (ramp_range _).1),
      indicator_of_mem hv,scaledProjection_mean (by positivity : 0 < r^4),
      abs_mul,abs_of_pos (by positivity : 0 < (r^4)^2)]
    refine (mul_le_of_le_one_left (by positivity) (ramp_range _).2).trans ?_
    let X := sampleMean (scaledProjection W f (r^4)) V
    have he : r^5*|X| ≤ X^2 + ballMass (r^4) V := by
      linarith only [sq_nonneg (r^5 - |X|),sq_abs X,hh,sq_nonneg X,
        (by positivity : 0 ≤ r^10)]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ r^3))
  rw [crowdWeight_zero (by positivity) hv,zero_mul,abs_zero,indicator_of_notMem hv]
  positivity

theorem tiny_projection (hr : 0 < ρ) (he : ρ^4 ≤ (n:ℝ)⁻¹) (W : Rate) (f : Velocity → ℝ)
    (V : Configuration n) :
    |sampleMean (projection W f) V| ≤
      sampleMean (scaledProjection W f ρ) V ^ 2 + (n:ℝ)⁻¹ := by
  rw [scaledProjection_mean hr,abs_mul,abs_of_pos (sq_pos_of_pos hr)]
  let X := sampleMean (scaledProjection W f ρ) V
  change ρ^2*|X| ≤ X^2 + (n:ℝ)⁻¹
  linarith only [sq_nonneg (ρ^2 - |X|),sq_abs X,he,sq_nonneg X,
    (by positivity : (0:ℝ) ≤ ρ^4)]

theorem SoftPart.crowded_projection_of_input (h : SoftPart b γ W K) (hs : BelowSpeed W (r^4))
    (hf : ShellInput W b f a m L) (hr : ClusterScale (crowdFactor a L) r)
    (hn : 0 < n) (he : 1 ≤ (n:ℝ)*r^16) (hF : EntropyPair F (tensorDensity f)) :
    Expected (ParticleFisher.law F)
      (fun V => |crowdWeight (r^4) (r^10) V * sampleMean (projection W f) V|)
      ((meanCost (projectionFactor a m L b.betaTwo) + 5/4) * r^3 * entropyScale F f) := by
  have hp := hr.pos
  have hi := h.projection_square_of_input hs hf (by positivity) (pow_le_one₀ hp.le hr.small) hn hF
  have hj := (hi.add (hf.rare hr hn he hF)).scale (by positivity : 0 ≤ r^3)
  have hm : Measurable (crowdWeight (n := n) (r^4) (r^10)) :=
    measurable_const.min (measurable_const.max
      (((ballMass_measurable _).div_const _).sub measurable_const))
  have hu := measurable_projection hf.density hf.continuous.measurable W
  refine (hj.mono (hm.mul (measurable_sampleMean hu)).abs (fun _ => abs_nonneg _)
    (crowd_projection hp W f)).trans (le_of_eq ?_)
  ring

theorem SoftPart.projection_square (h : SoftPart b γ W K) (hs : BelowSpeed W ρ)
    (hf : RegularSlice f a m L) (hr : 0 < ρ) (hu : ρ ≤ 1)
    (hn : 0 < n) (hF : EntropyPair F (tensorDensity f)) :
    Expected (ParticleFisher.law F)
      (fun V => sampleMean (scaledProjection W f ρ) V ^ 2)
      (meanCost (projectionFactor a m L b.betaTwo) * entropyScale F f) :=
  SoftPart.projection_square_of_input h hs (hf.shellInput h) hr hu hn hF

theorem SoftPart.crowded_projection (h : SoftPart b γ W K) (hs : BelowSpeed W (r^4))
    (hf : RegularSlice f a m L) (hr : ClusterScale (crowdFactor a L) r)
    (hn : 0 < n) (he : 1 ≤ (n:ℝ)*r^16) (hF : EntropyPair F (tensorDensity f)) :
    Expected (ParticleFisher.law F)
      (fun V => |crowdWeight (r^4) (r^10) V * sampleMean (projection W f) V|)
      ((meanCost (projectionFactor a m L b.betaTwo) + 5/4) * r^3 * entropyScale F f) :=
  SoftPart.crowded_projection_of_input h hs (hf.shellInput h) hr hn he hF

end FengWangKac.Boltzmann
