import FengWangKac.BoltzmannPredictFine

/-! # Averaging the empirical momentum and energy error over a prefix -/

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

def tailLabels (e : Fin j₀ ⊕ Fin m ≃ Fin n) : Fin m ↪ Fin n :=
  ⟨tailIndex e,fun _ _ h => Sum.inr.inj (e.injective h)⟩

theorem tail_join (e : Fin j₀ ⊕ Fin m ≃ Fin n) (x : Configuration j₀) (Y : Configuration m) :
    joinBlocks e (x,Y) ∘ tailLabels e = Y := by
  funext i
  exact joinBlocks_apply e (x,Y) (.inr i)

theorem charge_deviation (hF : EntropyPair F (tensorDensity g)) (hg : PositiveDensity g)
    (hj : j₀ ≤ n) (he : Expected volume
      (fun V => deviation f (V ∘ tailLabels (splitAt hj)) * F V) ε) :
    Expected volume (conditionalCharge F hj (devMean f)) ε := by
  let e := splitAt hj
  let J := F ∘ joinBlocks e
  let G := fun V => deviation f (V ∘ tailLabels e) * F V
  have hi : Integrable (G ∘ joinBlocks e) (volume.prod volume) :=
    (measurePreserving_joinBlocks e).integrable_comp_of_integrable he.integrable
  have hh : ∀ᵐ x ∂volume, ∀ᵐ Y ∂volume, (G ∘ joinBlocks e) (x,Y) =
      leftMarginal J x * (deviation f Y * conditional J x Y) := by
    filter_upwards [section_density hF hg e] with x hx
    filter_upwards [hx.2] with Y hY
    change deviation f (joinBlocks e (x,Y) ∘ tailLabels e) * J (x,Y) = _
    change J (x,Y) = leftMarginal J x * conditional J x Y at hY
    rw [tail_join,hY,mul_left_comm]
  obtain ⟨hv,ha,_⟩ := weighted_sections (p := leftMarginal J)
    (H := fun x Y => deviation f Y * conditional J x Y) hi hh
  exact ⟨hv,(ha.trans ((measurePreserving_joinBlocks e).integral_comp' G)).trans_le he.le⟩

theorem charge_excess (hs : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity g))
    (hg : PositiveDensity g) (hj : j₀ ≤ n) (h₂ : j₀+2 ≤ n) :
    Expected volume (conditionalCharge F hj (fun Q => pairExcess Q g))
      (blockD F g (j₀+2) - 2*blockD F g (j₀+1) + blockD F g j₀) := by
  obtain ⟨hi,he⟩ := conditional_excess hs hF hg hj h₂
  rw [conditionalMean,dif_pos hj] at he
  exact ⟨hi,he.le⟩

theorem charge_swing (hs : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity g))
    (hg : PositiveDensity g) (hj : j₀ ≤ n) {l o : Fin (n-j₀)} (h : l ≠ o)
    (hij : i ≠ j) (hu : swing surfaceRate hij F ≤ ε) :
    Expected volume (conditionalCharge F hj (swing surfaceRate h)) ε := by
  obtain ⟨hi,he⟩ := section_swing hF hg (splitAt hj) h
  exact ⟨hi,(he.trans (swing_common surfaceRate hs _ hij)).trans_le hu⟩

end Late
end FengWangKac.Boltzmann
