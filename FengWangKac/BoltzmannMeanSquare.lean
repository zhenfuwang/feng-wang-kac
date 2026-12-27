import FengWangKac.BoltzmannNormalizedGibbs
import FengWangKac.BoltzmannLocalizedLinear
import FengWangKac.BoltzmannSelectedLinear

/-! # A centered bounded empirical mean has small second moment at finite entropy -/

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

open Sharp.Rosenthal

def meanCost (A : ℝ) := (1+Sums.linearConstant)/Sums.linearScale (A^2)

theorem meanCost_pos (A : ℝ) : 0 < meanCost A :=
  div_pos (by unfold Sums.linearConstant; positivity) (Sums.linearScale_pos (sq_nonneg _))

theorem empirical_square (hn : 0 < n) (hf : PositiveDensity f)
    (hF : EntropyPair F (tensorDensity f)) (hm : Measurable P)
    (hz : (∫ v, P v ∂(hf.law : Measure Velocity)) = 0) (hb : ∀ v, |P v| ≤ A) :
    Expected (ParticleFisher.law F) (fun V => sampleMean P V ^ 2)
      (meanCost A * entropyScale F f) := by
  let μ := (hf.law : Measure Velocity)
  have hi : Expected μ (fun v => P v ^ 2) (A^2) := by
    refine (Expected.const μ (A^2)).mono (hm.pow_const 2) (fun _ => sq_nonneg _) ?_
    intro v
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb v) 2
  have he (V : Configuration n) (_ : V ∈ Set.univ) : ∑ i, P (V i)^2 ≤ A^2*n := by
    have hx (i : Fin n) : P (V i)^2 ≤ A^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb (V i)) 2
    refine (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hx i)).trans_eq ?_
    simp [mul_comm]
  have hp : 3/4 ≤ (law μ n).real Set.univ := by simp [μ]; norm_num
  have hu := localized_linear hn le_rfl MeasurableSet.univ hp hm hi.integrable hz hi.le he
  have heq (V : Configuration n) :
      Sums.linearScale (A^2) * (n * (sampleMean P V)^2) =
        Sums.linearScale (A^2)/n * (single P V)^2 := by
    change Sums.linearScale (A^2) * (n * ((n:ℝ)⁻¹ * single P V)^2) = _
    have hr : 0 < (n:ℝ) := by positivity
    field_simp
  have ht := normalized_gibbs hn hf hF (Sums.linearScale_pos (sq_nonneg A)) MeasurableSet.univ
    ((measurable_sampleMean hm).pow_const 2) (fun _ => sq_nonneg _)
    (by unfold Sums.linearConstant; positivity : 0 ≤ Sums.linearConstant)
    (by simp_rw [heq]; exact ⟨hu.1,hu.2⟩)
  simpa only [indicator_univ] using ht

end FengWangKac.Boltzmann
