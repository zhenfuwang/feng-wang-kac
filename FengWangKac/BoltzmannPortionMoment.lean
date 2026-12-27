import FengWangKac.BoltzmannPortionEntropy

/-! # Removing the energy cutoff in the initial moment -/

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

def shortMomentBound (C a : ℝ) := 16/(a/2)^2 * linearMoment C a

theorem LogSlice.initial_moment (hf : LogSlice f c C a A L) (hγ : VerySoft γ) :
    Integrable (fun v => f v * softMoment γ v) ∧
      (∫ v, f v * softMoment γ v) ≤ shortMomentBound C a := by
  have he := hf.bounds.linear_moment hf.density
  have hi := he.finite.const_mul (16/(a/2)^2)
  have hb (v : Velocity) : softMoment γ v ≤ 16/(a/2)^2 * exp (a/2*linearEnergy v) :=
    (softMoment_upper hγ v).trans (by
      simpa using weight_square he.pos (he.nonneg v) (t := 0)
        (by rw [abs_zero]; exact (half_pos he.pos).le))
  have hm : Integrable (softMoment γ) (hf.density.law : Measure Velocity) :=
    hi.mono' (continuous_softMoment γ).aestronglyMeasurable (ae_of_all _ fun v =>
      (Real.norm_of_nonneg (softMoment_pos γ v).le).le.trans (hb v))
  constructor
  · simpa only [mul_comm] using (velocityLaw_integrable hf.density).mp hm
  have hu := integral_mono hm hi hb
  rw [PositiveDensity.integral_law,integral_const_mul] at hu
  simpa only [shortMomentBound,mul_comm] using
    hu.trans (mul_le_mul_of_nonneg_left he.moment (by positivity))

theorem LogSlice.portion_moment (hf : LogSlice f c C a A L)
    (hγ : VerySoft γ) (hn : 2 ≤ n) :
    Tendsto (fun m : ℕ => retained (lowEnergy m n) (tensorDensity f) *
      momentAverage γ (hf.datum.portion m n)) atTop (𝓝 (∫ v, f v * softMoment γ v)) := by
  obtain ⟨hi,he⟩ := tensor_sampleMean hf.density (show 0 < n by omega)
    (hf.initial_moment hγ).1
  rw [← he]
  refine (retained_limit hn hi).congr' ?_
  filter_upwards [(hf.datum.retained_one hn).eventually (lt_mem_nhds zero_lt_one)] with m hm
  conv_lhs => unfold retained
  unfold momentAverage expectation
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hf.datum.portion_ae m n] with V hv
  rw [hv,conditioned,← mul_assoc,mul_inv_cancel_left₀ (show
    0 < retained (lowEnergy m n) (tensorDensity f) from hm).ne']
  by_cases hV : V ∈ lowEnergy m n <;> simp [hV]

end FengWangKac.Boltzmann
