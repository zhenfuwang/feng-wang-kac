import FengWangKac.BoltzmannPredictDeviation
import FengWangKac.BoltzmannPredictTelescope

/-! # An entropy increment bound with three explicitly separated errors -/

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

def differences (F : Configuration n → ℝ) (g : Velocity → ℝ) (r : ℕ) :=
  blockD F g (r+2) - 2 * blockD F g (r+1) + blockD F g r

theorem correction_expected (hs : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity g))
    (hg : PositiveDensity g) (hj : j₀ ≤ n) (h₂ : j₀+2 ≤ n)
    {l o : Fin (n-j₀)} (h : l ≠ o) (hij : i ≠ j)
    (hu : swing surfaceRate hij F ≤ ε)
    (he : Expected volume (fun V => deviation f (V ∘ tailLabels (splitAt hj)) * F V) ε)
    (hK : 0 ≤ K) (hB : 0 ≤ B) :
    Expected volume (conditionalCharge F hj (correction f g K B h))
      (K * (ε+ε) + B * differences F g j₀) := by
  have ha := charge_deviation hF hg hj he
  have hb := charge_swing hs hF hg hj h hij hu
  have hc := charge_excess hs hF hg hj h₂
  have hh := ((ha.add hb).scale hK).add (hc.scale hB)
  have hx : conditionalCharge F hj (correction f g K B h) =
      fun x => K * (conditionalCharge F hj (devMean f) x +
        conditionalCharge F hj (swing surfaceRate h) x) +
        B * conditionalCharge F hj (fun Q => pairExcess Q g) x := by
    funext x
    unfold conditionalCharge correction
    ring
  rw [hx]
  exact hh

theorem improved_increment (hs : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity g))
    (hg : PositiveDensity g) (hi : FisherLaw F I) (hm : MomentBound F δ M)
    (hj : j₀+2 ≤ n) (hC : 0 ≤ C) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hr : ∀ m : ℕ, ∀ l o : Fin m, ∀ h : l ≠ o, RowBound g δ C l (correction f g K B h))
    (hij : i ≠ j) (hu : swing surfaceRate hij F ≤ ε)
    (he : ∀ ι : Fin (n-j₀) ↪ Fin n,
      Expected volume (fun V => deviation f (V ∘ ι) * F V) ε) :
    blockStep (blockD F g) j₀ ≤ C * (1 + I^2 + M) + K*(ε+ε) + B*differences F g j₀ := by
  let l : Fin (n-j₀) := ⟨0,by omega⟩
  let o : Fin (n-j₀) := ⟨1,by omega⟩
  have h : l ≠ o := by simp [l,o]
  rw [add_assoc]
  exact row_increment hs hF hg hi hm (by omega) l hC (hr _ l o h)
    (correction_expected hs hF hg (by omega) hj h hij hu (he _) hK hB)

end Late
end FengWangKac.Boltzmann
