import FengWangKac.BoltzmannStaticChain

/-! # Uniform selection of a marginal order for the static entropy bound -/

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

theorem net_order (hδ : 0 < δ) :
    ∃ k₁ : ℕ, 0 < k₁ ∧ ∀ g, Density g → ∃ T, ∃ hT : Menu T, Net g δ T ∧
      ∀ F : Configuration k₁ → ℝ, Integrable F →
      ∀ (Y : ∀ k, Configuration k → ℝ) (J : ℝ) (Λ₁ : DeFinetti Y J), Integrable (Y k₁) →
        Marginal.variation F (Y k₁) ≤ δ →
        Marginal.expect F (hT.response g) ≤ Comparison.total Λ₁ g + 2*δ := by
  obtain ⟨r,hr⟩ := bounded_tests hδ
  obtain ⟨ε,hε,k,hk,h₁⟩ := sample_size r hδ
  refine ⟨k,hk,fun g hg => ?_⟩
  obtain ⟨T,hc,hT,ht⟩ := hr _ hg
  refine ⟨T,hT,ht,fun F hi Y J Λ₁ hy hv => ?_⟩
  have h₂ : noise T ε k ≤ δ :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)).trans h₁
  have h₃ := hT.mixture hg Λ₁ hy (Nat.cast_pos.mpr hk) hε
  have h₄ := expect_compare hi hy (hT.meas _ _) (hT.bound hg)
  linarith only [h₂,h₃,(abs_le.mp h₄).2,hv]

def remainder (m : ℕ) (B C M R I E : ℝ) :=
  (logCost m * B + C*M) / R^m * (1+I^2+E)

theorem tolerances (m : ℕ) (B C M R I E : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ base m B C M R δ I E + price C R*(4*δ) + δ ≤
      remainder m B C M R I E + ε := by
  obtain ⟨δ,hδ,h⟩ := small_factor hε
    (price C R * (2*(1+I^2+E)+4) + 1)
  refine ⟨δ,hδ,?_⟩
  unfold base coefficient remainder
  linarith only [h]

theorem block_size (k : ℕ) (a b : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, k+2 ≤ n ∧ ((k:ℝ)+2)*(a+b*2) ≤ n * δ := by
  obtain ⟨N,hN⟩ := exists_nat_gt (((k:ℝ)+2)*(a+b*2)/δ)
  refine ⟨max (k+2) N,fun n hn => ⟨(le_max_left ..).trans hn,?_⟩⟩
  exact (div_le_iff₀ hδ).mp (hN.le.trans (Nat.cast_le.mpr ((le_max_right ..).trans hn)))

end Static
end Late
end FengWangKac.Boltzmann
