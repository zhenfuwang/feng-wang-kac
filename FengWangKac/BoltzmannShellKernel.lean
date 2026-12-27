import FengWangKac.BoltzmannCrowdedPairs

/-! # The close-pair excess and its centered one-particle projection -/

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

def shellFactor (m L B : ℝ) := 2 * (softScale m L * B)
def projectionFactor (a m L B : ℝ) := softScale m L * B * inverseMass a L

theorem shellFactor_nonneg (m L : ℝ) (hB : 0 ≤ B) : 0 ≤ shellFactor m L B :=
  mul_nonneg two_pos.le (mul_nonneg (softScale_nonneg _ _) hB)

theorem projectionFactor_nonneg (ha : 0 < a) (m : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B) :
    0 ≤ projectionFactor a m L B :=
  mul_nonneg (mul_nonneg (softScale_nonneg _ _) hB) (inverseMass_nonneg ha hL)

theorem BelowSpeed.excess_zero (h : BelowSpeed W ρ) (hp : ρ < speed p) (f : Velocity → ℝ) :
    excess W f p = 0 := by
  have he (σ : Direction) : W (p,σ) = 0 := h _ hp
  simp only [excess,he,zero_mul,integral_zero]

namespace SoftPart

theorem shell_kernel_of_input (h : SoftPart b γ W K) (hs : OnShell W ρ) (hf : ShellInput W b f a m L)
    (hr : 0 < ρ) (hu : ρ ≤ 1) (p : Pair) :
    |excess W f p| ≤ shellFactor m L b.betaTwo / ρ * closePair ρ p := by
  by_cases hp : speed p ≤ ρ
  · rw [closePair,if_pos hp,mul_one,le_div_iff₀ hr]
    rcases le_or_gt (speed p) (ρ/2) with he|he
    · have hz (σ : Direction) : W (p,σ) = 0 := hs.2 _ he
      simp only [excess,hz,zero_mul,integral_zero,abs_zero]
      exact shellFactor_nonneg _ _ b.second_pos.le
    have hx := hf.excess W (fun _ => le_rfl) h.axial p (hp.trans hu)
    have hh := radialFactor_times_speed (γ := -3) le_rfl (speed_nonneg p) (hp.trans hu)
    have hy := (mul_le_mul hx (by linarith only [he] : ρ ≤ 2*speed p) hr.le
      ((abs_nonneg _).trans hx))
    unfold shellFactor
    linarith only [hy,mul_le_mul_of_nonneg_left hh
      (mul_nonneg (softScale_nonneg m L) b.second_pos.le)]
  rw [hs.1.excess_zero (not_le.mp hp),closePair,if_neg hp,mul_zero,abs_zero]

theorem projection_near_of_input (h : SoftPart b γ W K) (hs : BelowSpeed W ρ)
    (hf : ShellInput W b f a m L) (hr : 0 < ρ) (hu : ρ ≤ 1) (v : Velocity) :
    |projection W f v| ≤ projectionFactor a m L b.betaTwo * ρ^2 := by
  have hc := mul_nonneg (softScale_nonneg m L) b.second_pos.le
  have hi := (hf.radial_near hr v).scale hc
  rw [projection,← velocityLaw_integral hf.density (fun w => excess W f (v,w)),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi.integrable ?_).trans (hi.le.trans ?_)
  · filter_upwards with w
    rw [Real.norm_eq_abs]
    by_cases hw : w ∈ Metric.closedBall v ρ
    · rw [indicator_of_mem hw]
      exact hf.excess W (fun _ => le_rfl) h.axial (v,w) (le_trans (by
        rw [Metric.mem_closedBall,dist_comm,dist_eq_norm] at hw; exact hw) hu)
    have hp : ρ < speed (v,w) := by
      rw [Metric.mem_closedBall,dist_comm,dist_eq_norm] at hw
      exact not_le.mp hw
    rw [indicator_of_notMem hw,hs.excess_zero hp,abs_zero,mul_zero]
  rw [projectionFactor,← mul_assoc]

theorem projection_center_of_input (h : SoftPart b γ W K) (hf : ShellInput W b f a m L) :
    (∫ v, projection W f v ∂(hf.density.law : Measure Velocity)) = 0 := by
  rw [PositiveDensity.integral_law]
  exact (pairIntegrable_of_bounded h.bounded hf.density.integrable).projection_mass hf.density

theorem shell_kernel (h : SoftPart b γ W K) (hs : OnShell W ρ) (hf : RegularSlice f a m L)
    (hr : 0 < ρ) (hu : ρ ≤ 1) (p : Pair) :
    |excess W f p| ≤ shellFactor m L b.betaTwo / ρ * closePair ρ p :=
  shell_kernel_of_input h hs (hf.shellInput h) hr hu p

theorem projection_near (h : SoftPart b γ W K) (hs : BelowSpeed W ρ)
    (hf : RegularSlice f a m L) (hr : 0 < ρ) (hu : ρ ≤ 1) (v : Velocity) :
    |projection W f v| ≤ projectionFactor a m L b.betaTwo * ρ^2 :=
  projection_near_of_input h hs (hf.shellInput h) hr hu v

theorem projection_center (h : SoftPart b γ W K) (hf : RegularSlice f a m L) :
    (∫ v, projection W f v ∂(hf.density.law : Measure Velocity)) = 0 :=
  projection_center_of_input h (hf.shellInput h)

end SoftPart

end FengWangKac.Boltzmann
