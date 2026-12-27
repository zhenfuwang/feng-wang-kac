import FengWangKac.BoltzmannMatchingLimit

/-! # Converting collision-created matchings to a lower bound on the full relative entropy -/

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

open InformationTheory

namespace Matching.Pattern

variable (P : Pattern R)

def crowdCost (μ : Measure Velocity) (n : ℕ) :=
  (n:ℝ)*(n-1)/2 * ((μ.prod μ).real P.enlarged * (exp 1-1))

theorem test_exponential (μ : Measure Velocity) [IsProbabilityMeasure μ] (n : ℕ) :
    Expected (law μ n) (fun V => exp (1*P.test V)) (exp (P.crowdCost μ n)) := by
  refine (exponential (μ := μ) Finset.univ zero_le_one P.enlargedMeas).mono
    (measurable_const.mul P.test_meas).exp (fun _ => (exp_pos _).le) (fun V => ?_)
  simp only [one_mul]
  exact exp_le_exp.mpr (observable_le P.edgeMeas P.enlarge V)

variable [IsProbabilityMeasure μ]

theorem trade (hF : EntropyPair F (tensorDensity f))
    (hn : 0 < n) (h : r ≤ (n:ℝ)⁻¹ * expectation F P.test) :
    ENNReal.ofReal (n*r - P.crowdCost μ n) ≤ klDiv (ParticleFisher.law F) (law μ n) := by
  haveI := particle_law_probability hF.integrable_left hF.nonneg hF.mass
  by_cases hk : klDiv (ParticleFisher.law F) (law μ n) = ⊤
  · rw [hk]
    exact le_top
  have hu := measure_log_gibbs hk one_pos P.test_meas P.test_nonneg (P.test_exponential μ n)
  have hv := hu.le
  rw [div_one,← expectation_law hF] at hv
  rw [le_inv_mul_iff₀ (show (0:ℝ) < n by exact_mod_cast hn)] at h
  exact (ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mpr (h.trans hv))).trans_eq
    (ENNReal.ofReal_toReal hk)

theorem full_trade (hf : LogSlice f c C a A L) (hn : 2 ≤ n) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ θ l D) (hc : TestBound kernelPair B)
    (hg : ∀ᶠ ε in 𝓝[>] (0:ℝ),
      Creates (largeCut b γ ε) P.marked P.first P.second P.edge R d₀)
    (ht : t ∈ Icc 0 1) (hm : (∫ v in P.marked, f v) ≤ t) :
    let X := hf.datum.solution hn hb.folded hγ.nonpos t
    ENNReal.ofReal ((n:ℝ) * P.gain f B C a L b d₀ (largeFrequency b γ 1) t -
      P.crowdCost μ n) ≤ klDiv (ParticleFisher.law X) (law μ n) := by
  have hi := (hf.datum.law hn hb.folded hγ.nonpos ht.1).entropy_pair hf.density hf.bounds
  exact P.trade hi (by omega) (P.full_gain hf hn hγ hb hc hg ht hm)

theorem density_trade (hf : PositiveDensity f) (hF : EntropyPair F (tensorDensity f))
    (hn : 0 < n) (h : r ≤ (n:ℝ)⁻¹ * expectation F P.test) :
    r - (n:ℝ)⁻¹ * P.crowdCost (velocityLaw f) n ≤ normalizedEntropy F (tensorDensity f) := by
  have hi := bounded_product hF.integrable_left P.test_meas P.test_bound
  have hu := entropy_lower hf hF P.enlargedMeas hi (observable_le P.edgeMeas P.enlarge)
  rw [totalEntropy_eq hn] at hu
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  refine (sub_le_sub h le_rfl).trans ?_
  rw [← mul_sub,inv_mul_le_iff₀ hp]
  exact hu

end Matching.Pattern

end FengWangKac.Boltzmann
