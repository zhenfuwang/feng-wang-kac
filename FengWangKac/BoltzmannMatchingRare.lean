import FengWangKac.BoltzmannMatchingIsolation
import FengWangKac.BoltzmannShortDrop

/-! # An empirical rare-event bound from entropy relative to the initial product -/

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
variable {U' V' a' b' c' d' : Configuration n}
variable {P₁ P₂ : Pair → ℝ} {A₁ A₂ : Set Pair} {T₁ T₂ : ℝ} {x₀ y₀ z₀ : Velocity}
open scoped ContDiff
variable {H₁ H₂ H₃ : Set Velocity} {A₃ A₄ : Set Pair}

namespace Matching

theorem mark_integrable (hF : Integrable F) (hm : MeasurableSet H₁) :
    Integrable (fun V => F V * sampleSum (mark H₁) V) := by
  simp only [sampleSum,Finset.mul_sum]
  refine integrable_finset_sum _ fun i _ => ?_
  have he := (mark_meas hm).comp (measurable_pi_apply i (X := fun _ : Fin n => Velocity))
  simpa only [mul_comm] using hF.bdd_mul he.aestronglyMeasurable
    ⟨1,fun X => (Real.norm_of_nonneg (mark_nonneg _ _)).le.trans (mark_le H₁ (X i))⟩

theorem mark_exponential (hf : PositiveDensity f) (hm : MeasurableSet H₁) :
    Integrable (expWeight f (mark H₁) 1) ∧
      (∫ v, expWeight f (mark H₁) 1 v) = 1 + (exp 1-1)*(∫ v in H₁, f v) := by
  have he : expWeight f (mark H₁) 1 =
      fun v => f v + (exp 1-1)*H₁.indicator f v := by
    funext v
    by_cases h : v ∈ H₁
    · simp only [expWeight,mark,indicator_of_mem h,one_mul]
      ring
    simp [expWeight,mark,h]
  rw [he]
  have hi := (hf.integrable.indicator hm).const_mul (exp 1-1)
  refine ⟨hf.integrable.add hi,?_⟩
  rw [integral_add hf.integrable hi,integral_const_mul,integral_indicator hm,hf.mass]

theorem rare (hf : PositiveDensity f) (hn : 0 < n) (hF : EntropyPair F (tensorDensity f))
    (hm : MeasurableSet H₁) :
    expectation F (sampleMean (mark H₁)) ≤ normalizedEntropy F (tensorDensity f) +
      (exp 1-1)*(∫ v in H₁, f v) := by
  obtain ⟨hi,he⟩ := mark_exponential hf hm
  have hh := empirical_gibbs hn hF one_pos hi (mark_integrable hF.integrable_left hm)
  rw [div_one,he] at hh
  have hp : 0 ≤ (exp 1-1)*(∫ v in H₁, f v) :=
    mul_nonneg (sub_nonneg.mpr (one_le_exp zero_le_one)) (integral_nonneg fun _ => (hf.pos _).le)
  have hh' := log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg zero_lt_one hp)
  exact hh.trans (add_le_add le_rfl (by linarith only [hh']))


def rareCost (C a L : ℝ) (b : Angular) := shortConstant C a L b.betaTwo + (exp 1-1)

theorem rare_short (hf : LogSlice f c C a A L) (hn : 2 ≤ n) (hw : W.pair.Bounded K)
    (hγ : VerySoft γ) (hb : b.Folded) (he : ∀ z, W z ≤ full b γ z)
    (hm : MeasurableSet H₁) (ht : t ∈ Icc 0 1) (hs : s ∈ Icc 0 t)
    (hD : (∫ v in H₁, f v) ≤ t) :
    expectation (hf.datum.boundedFlow hn hw s) (sampleMean (mark H₁)) ≤ rareCost C a L b * t := by
  have hx := (hf.datum.bounded_law hn hw hs.1).entropy_pair hf.density hf.bounds
  have hu := hf.short_initial hn hw hγ hb he (show s ∈ Icc 0 1 from ⟨hs.1,hs.2.trans ht.2⟩)
  have hp : 0 ≤ shortConstant C a L b.betaTwo := by
    have := b.second_pos
    have := linearMoment_nonneg hf.bounds.upper_pos.le a
    unfold shortConstant shortMomentBound
    positivity
  rw [rareCost,add_mul]
  exact (rare hf.density (by omega) hx hm).trans (add_le_add
    (hu.trans (mul_le_mul_of_nonneg_left hs.2 hp))
    (mul_le_mul_of_nonneg_left hD (sub_nonneg.mpr (one_le_exp zero_le_one))))

end Matching

end FengWangKac.Boltzmann
