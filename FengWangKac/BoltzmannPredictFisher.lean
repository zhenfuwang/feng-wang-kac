import FengWangKac.BoltzmannPredictRotate

/-! # Averaged Fisher information for the next unrevealed velocity -/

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

def site (h : 1 ≤ m) (Q : Configuration m → ℝ) (v : Velocity) :=
  marginalDensity h Q (single v)

theorem conditional_row (hs : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity f))
    (hf : PositiveDensity f) (hj : j₀+1 ≤ n) :
    let P := marginalDensity (show j₀ ≤ n by omega) F
    let Q := remainderLaw (show j₀ ≤ n by omega) F
    let h : 1 ≤ n-j₀ := by omega
    ∀ᵐ x ∂volume, 0 < P x →
      (fun v => (P x)⁻¹ * row (marginalDensity hj F) x v) =ᵐ[volume] site h (Q x) := by
  intro P Q h
  let e := splitAt (show j₀ ≤ n by omega)
  let d := splitAt h
  let B := leftMarginal (F ∘ joinBlocks (extendBlock e d))
  let K := B ∘ joinBlocks finSumFinEquiv
  filter_upwards [nested_block hF hf e d,selected_row hs (extendBlock e d) hj] with x hx he hp
  have hm : leftMarginal K x = P x := hx.1
  have hh : conditional K x = marginalDensity h (Q x) := hx.2
  filter_upwards [he] with v hv
  change (P x)⁻¹ * row (marginalDensity hj F) x v = marginalDensity h (Q x) (single v)
  rw [← hh,conditional,hm,div_eq_inv_mul,hv]
  rfl

theorem row_cost (hs : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity f))
    (hf : PositiveDensity f) (hi : FisherLaw F I) (hj : j₀+1 ≤ n) :
    let P := marginalDensity (show j₀ ≤ n by omega) F
    let Q := remainderLaw (show j₀ ≤ n by omega) F
    let h : 1 ≤ n-j₀ := by omega
    ∃ J : Configuration j₀ → ℝ, Expected volume J (I^2) ∧
      ∀ᵐ x ∂volume, 0 ≤ J x ∧
        (0 < P x → OneCost (site h (Q x)) ((P x)⁻¹ * J x)) := by
  intro P Q h
  have hm := hF.marginal hf hj
  have hl : FisherLaw (marginalDensity hj F) I :=
    ⟨hm.integrable_left,hm.nonneg,hm.mass,hi.level,ParticleFI.Marginal.transfer hf hF hs hj hi.fisher⟩
  obtain ⟨J,_,he,ha⟩ := hl.sections
  refine ⟨J,he,?_⟩
  filter_upwards [ha,conditional_row hs hF hf hj] with x hx hy
  exact ⟨hx.1,fun hp => (hx.2.scale (inv_nonneg.mpr hp.le)).congr (hy hp)⟩

end Late
end FengWangKac.Boltzmann
