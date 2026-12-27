import FengWangKac.BoltzmannAngularTensor
import FengWangKac.BoltzmannBobylev

/-! # Exact second-order gain at the two Fourier frequencies -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p q : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open Sums
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}

def freqAxis (ξ : Velocity) := incoming (ξ,0)

theorem axis_scale (ξ : Velocity) : ‖ξ‖ • (freqAxis ξ : Velocity) = ξ := by
  simpa only [speed,relative,sub_zero,freqAxis] using relative_eq (ξ,0)

theorem axis_projected (v ξ : Velocity) :
    ‖ξ‖ * projected v (freqAxis ξ) = ⟪v,ξ⟫_ℝ := by
  rw [projected,← real_inner_smul_right,axis_scale]

theorem split_components (ξ : Velocity) (σ : Direction) :
    splitFreq ξ σ = ((2:ℝ)⁻¹ • ξ + (2:ℝ)⁻¹ • (‖ξ‖ • (σ : Velocity)),
      (2:ℝ)⁻¹ • ξ - (2:ℝ)⁻¹ • (‖ξ‖ • (σ : Velocity))) := by
  simp [splitFreq,outgoing,assemble,center,speed,relative]

def splitDiff (P : Velocity → ℝ) (ξ : Velocity) (σ : Direction) :=
  P (splitFreq ξ σ).1 + P (splitFreq ξ σ).2 - P ξ

theorem split_inner_squared (v ξ : Velocity) (σ : Direction) :
    splitDiff (fun z => ⟪v,z⟫_ℝ^2) ξ σ =
      ‖ξ‖^2/2 * projected v σ^2 - ⟪v,ξ⟫_ℝ^2/2 := by
  simp only [splitDiff,split_components,inner_add_right,inner_sub_right,real_inner_smul_right,
    projected]
  ring

theorem split_squared_average (hb : b.Cutoff) (v ξ : Velocity) :
    (∫ σ, splitDiff (fun z => ⟪v,z⟫_ℝ^2) ξ σ ∂angleLaw b (freqAxis ξ)) =
      3*b.variance/4 * (‖v‖^2/3*‖ξ‖^2 - ⟪v,ξ⟫_ℝ^2) := by
  haveI := angleLaw_prob hb (freqAxis ξ)
  simp only [split_inner_squared]
  rw [integral_sub ((projected_integrable hb (freqAxis ξ) v).const_mul _)
    (integrable_const _),integral_const_mul,projected_second hb,
    show (∫ _ : Direction, ⟪v,ξ⟫_ℝ^2/2 ∂angleLaw b (freqAxis ξ)) = ⟪v,ξ⟫_ℝ^2/2 by simp,
    ← axis_projected]
  ring

theorem split_norm_left (ξ : Velocity) (σ : Direction) :
    ‖(splitFreq ξ σ).1‖^2 = ‖ξ‖^2 * ((1+dot (freqAxis ξ) σ)/2) := by
  rw [split_components]
  simp only [norm_add_sq_real,norm_smul,Real.norm_of_nonneg (show 0 ≤ (2:ℝ)⁻¹ by positivity),
    Real.norm_of_nonneg (norm_nonneg _),unit_norm,real_inner_smul_left,real_inner_smul_right]
  have he : ⟪ξ,(σ:Velocity)⟫_ℝ = ‖ξ‖ * dot (freqAxis ξ) σ := by
    rw [dot,← real_inner_smul_left,axis_scale]
  rw [he]
  ring

theorem split_norm_right (ξ : Velocity) (σ : Direction) :
    ‖(splitFreq ξ σ).2‖^2 = ‖ξ‖^2 * ((1-dot (freqAxis ξ) σ)/2) := by
  linarith only [split_energy ξ σ,split_norm_left ξ σ]

end FengWangKac.Boltzmann
