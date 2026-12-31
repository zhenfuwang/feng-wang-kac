import FengWangKac.BoltzmannPredictSite

/-! # A single-velocity entropy estimate with a remainder on the unrevealed block -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Late
open Continuation Continuation.PairLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {m : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
variable {I J B' : ℝ}
variable {ρ : Velocity → ℝ} {q₁ : Velocity → ℝ} {q₂ H : Pair → ℝ}
variable {hf : PositiveDensity f} {hg : PositiveDensity g}
variable {E : Type*} [MeasurableSpace E] {π₀ : Measure E}
variable {D₀ : Jump π₀} {y : E → ℝ} {U : E × Direction → ℝ} {P : Event → ℝ}
open ParticleFI ParticleFI.Marginal
variable {a₀ j₀ k₀ n₀ : ℕ} {i₀ i₁ : Fin m}
variable {e : Fin j₀ ⊕ Fin m ≃ Fin n}

def weight (δ : ℝ) (v : Velocity) := bracket v ^ (2+δ)
def weigh (δ : ℝ) (i : Fin n) (F : Configuration n → ℝ) (V : Configuration n) :=
  F V * weight δ (V i)

theorem weight_meas (δ : ℝ) : Measurable (weight δ) :=
  (show Measurable bracket by unfold bracket; fun_prop).pow_const _

theorem positive_count (i : Fin n) : 1 ≤ n := Nat.succ_le_of_lt ((Nat.zero_le i).trans_lt i.isLt)

def RowBound (g : Velocity → ℝ) (δ C : ℝ) (i : Fin n)
    (D : (Configuration n → ℝ) → ℝ) : Prop :=
  ∀ F : Configuration n → ℝ, ∀ J : ℝ, ExchangeableDensity F →
    EntropyPair F (tensorDensity g) → 0 ≤ J →
    OneCost (site (positive_count i) F) J → Integrable (weigh δ i F) →
    blockD F g 1 ≤ C * (1 + J + marginalMean F i (weight δ)) + D F

theorem row_fields (hs : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity g))
    (hg : PositiveDensity g) (hJ : 0 ≤ J)
    (hc : OneCost (site (positive_count i) F) J) (hi : Integrable (weigh δ i F))
    (he : site (positive_count i) F =ᵐ[volume] ρ) :
    ParticleFisherBound (tensorDensity (N := 1) ρ) (√J) ∧
    Integrable (fun v => bracket v^(2+δ) * ρ v) ∧
    (∫ v, bracket v^(2+δ) * ρ v) = marginalMean F i (weight δ) ∧
    velocityEntropy ρ g = blockD F g 1 := by
  obtain ⟨ha,hb⟩ := site_test hs hF hg (positive_count i) i (weight_meas δ)
  have ht : (fun v => site (positive_count i) F v * weight δ v) =ᵐ[volume]
      (fun v => bracket v^(2+δ) * ρ v) :=
    he.mono fun v hv => by dsimp; rw [hv,mul_comm]; rfl
  refine ⟨(hc.congr he).fisher hJ,(ha.mp hi).congr ht,
    ((integral_congr_ae ht.symm).trans hb.symm),?_⟩
  rw [← site_entropy (positive_count i)]
  exact integral_congr_ae (he.mono fun v hv => by dsimp; rw [hv])

def MomentBound (F : Configuration n → ℝ) (δ M : ℝ) :=
  ∀ i : Fin n, Expected volume (weigh δ i F) M

theorem MomentBound.standard (h : MomentBound F δ M) (i : Fin n) :
    Expected volume (fun V => bracket (V i)^(2+δ) * F V) M := by
  simp_rw [mul_comm _ (F _)]
  exact h i

end Late
end FengWangKac.Boltzmann
