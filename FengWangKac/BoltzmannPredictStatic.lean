import FengWangKac.BoltzmannPredictCorrection

/-! # A finite-particle entropy criterion with uniform control of the final labels -/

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

def SampleBound (f : Velocity → ℝ) (F : Configuration n → ℝ) (m : ℕ) (ε : ℝ) : Prop :=
  ∀ r : ℕ, m ≤ r → ∀ ι : Fin r ↪ Fin n,
    Expected volume (fun V => deviation f (V ∘ ι) * F V) ε

theorem small_factor (h : 0 < ε) (x : ℝ) : ∃ y : ℝ, 0 < y ∧ y*x ≤ ε := by
  have hp : 0 < |x| + 1 := by positivity
  refine ⟨ε / (|x|+1),by positivity,?_⟩
  exact (mul_le_mul_of_nonneg_left ((le_abs_self x).trans
    (le_add_of_nonneg_right zero_le_one)) (div_nonneg h.le hp.le)).trans_eq
    (div_mul_cancel₀ _ hp.ne')

theorem static_bound (hf : LogSlice f c C a A L) (hδ : 0 < δ) (I M : ℝ)
    (hε : 0 < ε) :
    let g := equilibriumDensity f
    ∃ η : ℝ, 0 < η ∧ ∃ B : ℝ, 0 ≤ B ∧ ∃ D : ℝ, 0 ≤ D ∧
    ∀ m n : ℕ, 2 ≤ m → m ≤ n → ∀ F : Configuration n → ℝ,
      ExchangeableDensity F → EntropyPair F (tensorDensity g) →
      FisherLaw F I → MomentBound F δ M → SampleBound f F m η →
      ∀ i j : Fin n, ∀ h : i ≠ j, swing surfaceRate h F ≤ η →
        n * normalizedEntropy F (tensorDensity g) ≤ n*ε + (B+m)*D := by
  intro g
  obtain ⟨D,hD,hu⟩ := increment_bound hf hδ I M
  obtain ⟨C₁,hC₁,hc⟩ := small_factor (half_pos hε) (1 + I^2 + M)
  obtain ⟨K,hK,B,hB,hr⟩ := fine hf hδ hC₁
  obtain ⟨η,hη,hk⟩ := small_factor (half_pos hε) (2*K)
  have hg : PositiveDensity g := thermal_density (heat_pos hf) _
  refine ⟨η,hη,B,hB,D,hD,?_⟩
  intro m n hm hn F hs hF hi hw he i j h hj
  refine sum_entropy hs hF hg hε.le hB hm hn (hu n F hs hF hi hw) ?_
  intro r hp
  have hv := improved_increment hs hF hg hi hw (show r+2 ≤ n by omega)
    hC₁.le hK hB hr h hj (he _ (by omega))
  exact hv.trans (add_le_add (by linarith only [hc,hk]) le_rfl)

end Late
end FengWangKac.Boltzmann
