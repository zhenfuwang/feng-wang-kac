import FengWangKac.BoltzmannStaticRow

/-! # Exact cancellation of averaged energy charges in entropy increments -/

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

structure Balance (F : Configuration n → ℝ) (g : Velocity → ℝ) (E : ℝ) : Prop where
  moments : MomentBound F 0 E
  exact : ∀ i : Fin n, marginalMean F i (weight 0) = energyMean g

theorem charge_cost (hF : EntropyPair F (tensorDensity g))
    (hg : Reference g m C M) (hm : Balance F g E₁) (hR : 1 ≤ R)
    (hj : j₀ ≤ n) (i : Fin (n-j₀))
    (hp : Expected volume (conditionalCharge F hj P₃) B) :
    Expected volume (conditionalCharge F hj (charge g C R i P₃)) (price C R * B) := by
  let p := marginalDensity hj F
  let q := remainderLaw hj F
  let e := splitAt hj
  have ht := (hm.moments (tailIndex e i)).integrable
  obtain ⟨hi,he,_⟩ := section_mean hF hg.law e i (g := weight 0) ht
  have h₁ : Integrable (fun x => p x * marginalMean (q x) i (weight 0)) := hi
  have h₂ : (∫ x, p x * marginalMean (q x) i (weight 0)) = energyMean g :=
    he.trans (hm.exact _)
  have hp₁ : Integrable p := (hF.marginal hg.law hj).integrable_left
  have hp₂ : (∫ x, p x) = 1 := (hF.marginal hg.law hj).mass
  have h₃ : Expected volume (fun x => p x * marginalMean (q x) i (weight 0) -
      p x * energyMean g) 0 := by
    refine ⟨h₁.sub (hp₁.mul_const _),?_⟩
    rw [integral_sub h₁ (hp₁.mul_const _),h₂,integral_mul_const,hp₂,one_mul,sub_self]
  have hx := (hp.scale (price_pos hg.level hR).le).add (h₃.scale hg.level)
  have hy : conditionalCharge F hj (charge g C R i P₃) =
      fun x => price C R * conditionalCharge F hj P₃ x +
        C * (p x * marginalMean (q x) i (weight 0) - p x * energyMean g) := by
    funext x
    unfold conditionalCharge charge p q
    ring
  rw [hy]
  simpa only [mul_zero,add_zero] using hx

theorem increment (hs : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity g))
    (hg : Reference g m C M) (hi : FisherLaw F I) (hm : Balance F g E₁)
    (hB : 0 < B) (hb : Budget B) (hR : 1 ≤ R) (hδ : 0 ≤ δ) (hj : j₀+1 ≤ n)
    (i : Fin (n-j₀)) (hp : Predicts g δ i P₃)
    (hc : Expected volume (conditionalCharge F (show j₀ ≤ n by omega) P₃) A) :
    blockStep (blockD F g) j₀ ≤
      coefficient m B C M R δ * (1 + I^2 + E₁) + price C R * A :=
  row_increment hs hF hg.law hi hm.moments hj i
    (coefficient_nn m hB hg.level hg.budget hR hδ) (row_bound hg hb hR hp)
      (charge_cost hF hg hm hR _ i hc)

end Static
end Late
end FengWangKac.Boltzmann
