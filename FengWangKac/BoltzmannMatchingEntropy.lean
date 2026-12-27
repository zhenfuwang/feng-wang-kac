import FengWangKac.BoltzmannMatchingExponential
import FengWangKac.BoltzmannNormalizedGibbs

/-! # A lower bound on total entropy from the expected matching number -/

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
variable {g : Velocity → ℝ} {v w ξ η : Velocity}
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
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}

namespace Sums
open InformationTheory
variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {P : α → ℝ}

theorem measure_log_gibbs (h : klDiv ν μ ≠ ∞) (hs : 0 < s)
    (hm : Measurable P) (hp : ∀ x, 0 ≤ P x)
    (he : Expected μ (fun x => exp (s * P x)) (exp C)) :
    Expected ν P (((klDiv ν μ).toReal + C) / s) := by
  have ha := (klDiv_ne_top_iff.mp h).1
  have hi : Integrable (expWeight (fun _ => 1) P s) μ := by
    unfold expWeight
    simpa only [one_mul] using he.integrable
  have hz := (entropic_rn h).partition_pos hi
  obtain ⟨hu,hv⟩ := (entropic_rn h).nonnegative_test hs hi hm.aemeasurable (ae_of_all _ hp)
  have hh := log_le_log hz (show (∫ z, expWeight (fun _ => 1) P s z ∂μ) ≤ exp C by
    simpa only [expWeight,one_mul] using he.le)
  rw [log_exp] at hh
  simp only [expWeight,one_mul] at hh hv
  simp only [div_one,integral_rnDeriv_mul_log ha] at hv
  rw [toReal_klDiv_of_measure_eq ha (by simp)]
  simp only [← smul_eq_mul,integrable_rnDeriv_smul_iff ha] at hu
  refine ⟨hu,?_⟩
  rw [← integral_rnDeriv_smul (f := P) ha]
  exact hv.trans (div_le_div_of_nonneg_right (add_le_add le_rfl hh) hs.le)

end Sums

theorem product_log_gibbs (hf : PositiveDensity f) (hF : EntropyPair F (tensorDensity f))
    (hs : 0 < s) (hm : Measurable Φ) (hp : ∀ V, 0 ≤ Φ V)
    (he : Expected (law (hf.law : Measure Velocity) n) (fun V => exp (s*Φ V)) (exp C)) :
    Expected (ParticleFisher.law F) Φ ((totalEntropy F (tensorDensity f) + C)/s) := by
  haveI := particle_law_probability hF.integrable_left hF.nonneg hF.mass
  obtain ⟨hk,ht⟩ := particle_kl hF
  rw [hf.tensor_law] at hk ht
  have hu := measure_log_gibbs hk hs hm hp he
  rw [ht] at hu
  exact hu

namespace Matching

variable {E : Set Pair}

def edgeMass (f : Velocity → ℝ) (E : Set Pair) :=
  ((velocityLaw f).prod (velocityLaw f)).real E

theorem entropy_lower (hf : PositiveDensity f) (hF : EntropyPair F (tensorDensity f))
    (hE : MeasurableSet E) (hi : Integrable (fun V => F V * Φ V))
    (he : ∀ V, Φ V ≤ (number Finset.univ E V : ℝ)) :
    expectation F Φ - (n:ℝ)*(n-1)/2 * (edgeMass f E * (exp 1-1)) ≤
      totalEntropy F (tensorDensity f) := by
  have hm : Measurable (fun V : Configuration n => (number Finset.univ E V : ℝ)) :=
    (measurable_of_countable (fun k : ℕ => (k:ℝ))).comp (measurable_number _ hE)
  have hu := product_log_gibbs hf hF one_pos hm (fun _ => Nat.cast_nonneg _)
    (exponential _ zero_le_one hE)
  rw [div_one] at hu
  exact sub_le_iff_le_add.mpr (expected_upper hF hu hi he)

end Matching

end FengWangKac.Boltzmann
