import FengWangKac.BoltzmannStaticEnergy

/-! # Averaging conditional predictions by exchangeability -/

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

theorem fixed_charge (hF : EntropyPair F (tensorDensity g)) (hg : PositiveDensity g)
    (hj : j₀ ≤ n) (a : ℝ) :
    Expected volume (conditionalCharge F hj (fun _ => a)) a := by
  have hu := hF.marginal hg hj
  refine ⟨hu.integrable_left.mul_const a,?_⟩
  simp only [conditionalCharge,integral_mul_const,hu.mass,one_mul,le_refl]

theorem projected_charge (hs : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity g))
    (hg : PositiveDensity g) (hh : Density h) (hT : Menu T₁)
    (hj : j₀ ≤ n) (hk : k₁ ≤ n) (ι : Fin k₁ ↪ Fin (n-j₀)) :
    Expected volume (conditionalCharge F hj (payment ι (hT.response h)))
      (Marginal.expect (marginalDensity hk F) (hT.response h)) := by
  let e := splitAt hj
  let J := F ∘ joinBlocks e
  let G := fun V => hT.response h ((V ∘ tailLabels e) ∘ ι) * F V
  obtain ⟨h₀,h₁⟩ := selection_test hg hF hs hk (ι.trans (tailLabels e)) (hT.meas h _)
  have hi₀ : Integrable G := h₀.mpr (hT.integrable hh (hF.marginal hg hk).integrable_left)
  have hi : Integrable (G ∘ joinBlocks e) (volume.prod volume) :=
    (measurePreserving_joinBlocks e).integrable_comp_of_integrable hi₀
  have hx : ∀ᵐ x ∂volume, ∀ᵐ Y ∂volume, (G ∘ joinBlocks e) (x,Y) =
      leftMarginal J x * (hT.response h (Y ∘ ι) * conditional J x Y) := by
    filter_upwards [section_density hF hg e] with x hx
    filter_upwards [hx.2] with Y hY
    change hT.response h ((joinBlocks e (x,Y) ∘ tailLabels e) ∘ ι) * J (x,Y) = _
    change J (x,Y) = leftMarginal J x * conditional J x Y at hY
    rw [tail_join,hY,mul_left_comm]
  obtain ⟨hv,ha,_⟩ := weighted_sections (p := leftMarginal J)
    (H := fun x Y => hT.response h (Y ∘ ι) * conditional J x Y) hi hx
  exact ⟨hv,((ha.trans ((measurePreserving_joinBlocks e).integral_comp' G)).trans h₁).le⟩

def forecast (g h : Velocity → ℝ) (hT : Menu T₁)
    (ι : Fin k₁ ↪ Fin n) (F : Configuration n → ℝ) :=
  2 * payment ι (hT.response h) F + velocityL1 g h

theorem forecast_charge (hs : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity g))
    (hg : PositiveDensity g) (hh : Density h) (hT : Menu T₁)
    (hj : j₀ ≤ n) (hk : k₁ ≤ n) (ι : Fin k₁ ↪ Fin (n-j₀)) :
    Expected volume (conditionalCharge F hj (forecast g h hT ι))
      (2 * Marginal.expect (marginalDensity hk F) (hT.response h) + velocityL1 g h) := by
  have hm := projected_charge hs hF hg hh hT hj hk ι
  have hc := fixed_charge hF hg hj (velocityL1 g h)
  have he : conditionalCharge F hj (forecast g h hT ι) =
      fun x => 2 * conditionalCharge F hj (payment ι (hT.response h)) x +
        conditionalCharge F hj (fun _ => velocityL1 g h) x := by
    funext x
    unfold conditionalCharge forecast
    ring
  rw [he]
  exact (hm.scale zero_le_two).add hc

end Static
end Late
end FengWangKac.Boltzmann
