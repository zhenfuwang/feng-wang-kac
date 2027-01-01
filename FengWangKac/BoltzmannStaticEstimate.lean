import FengWangKac.BoltzmannStaticNear

/-! # A uniform static entropy bound from one marginal near a de Finetti mixture -/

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
open Continuation.Viscosity Continuation.Viscosity.Comparison
namespace Static
variable {x₀ y₀ w₀ z₀ H₁ P₀ D₁ Q₁ S₀ m₀ : ℝ} {k₁ : ℕ} {ξ η : Velocity → ℝ}
variable {T₁ : Finset (Velocity → ℝ)} {r₁ : ℝ}
open Sharp.Rosenthal
variable {Y₁ : ∀ k, Configuration k → ℝ} {Λ₁ : DeFinetti Y₁ I}
variable {P₂ : (Configuration n → ℝ) → ℝ} {M₀ E₁ J₀ a₁ b₁ : ℝ}
variable {P₃ : (Configuration (n-j₀) → ℝ) → ℝ}
variable {r₀ N₀ : ℕ} {F₁ : Configuration k₁ → ℝ} {U₁ : ∀ k, ℝ → Configuration k → ℝ}

/-- A single marginal order suffices for all references with the specified
floor and moment budget. No information on the past of the law is used. -/
theorem estimate (m : ℕ) (hB : 0 < B) (hb : Budget B) (C M R I E : ℝ)
    (hR : 1 ≤ R) (hE : 0 ≤ E) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ k : ℕ, 0 < k ∧ ∃ N : ℕ,
    ∀ n ≥ N, ∀ F : Configuration n → ℝ, ∀ g,
    ExchangeableDensity F → EntropyPair F (tensorDensity g) → Density g →
    Reference g m C M → FisherLaw F I → Balance F g E →
    ∀ (Y : ∀ j, Configuration j → ℝ) (J : ℝ) (Λ₁ : DeFinetti Y J), Integrable (Y k) →
    ∀ hkn : k ≤ n, Marginal.variation (marginalDensity hkn F) (Y k) ≤ δ →
      normalizedEntropy F (tensorDensity g) ≤
        remainder m B C M R I E + 2*price C R * Comparison.total Λ₁ g + ε := by
  obtain ⟨δ,hδ,hd⟩ := tolerances m B C M R I E hε
  obtain ⟨k,hk,ht⟩ := net_order hδ
  obtain ⟨N,hN⟩ := block_size k (base m B C M R δ I E) (price C R) hδ
  refine ⟨δ,hδ,k,hk,N,?_⟩
  intro n hn F g hs hF hg hr hi hm Y J Λ₁ hy hkn hv
  obtain ⟨T,hT,he,hx⟩ := ht g hg
  obtain ⟨hn₁,hn₂⟩ := hN n hn
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hu := hx _ (hF.marginal hr.law hkn).integrable_left Y J Λ₁ hy hv
  have ha := entropy_block hs hF hr hi hm hE hB hb hR hδ.le hg hT he hk hn₁ hkn
  have h₀ : velocityL1 g g = 0 := by simp [velocityL1]
  dsimp only at ha
  rw [h₀,add_zero] at ha
  have hl := mul_le_mul_of_nonneg_left hu (price_pos hr.level hR).le
  apply le_of_mul_le_mul_left _ hn'
  linarith only [ha,hn₂,mul_le_mul_of_nonneg_left hd hn'.le,mul_le_mul_of_nonneg_left hl hn'.le]

end Static
end Late
end FengWangKac.Boltzmann
