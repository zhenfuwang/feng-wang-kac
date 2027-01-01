import FengWangKac.BoltzmannStaticNet

/-! # Product probability laws for nonnegative densities allowing vacuum -/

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

open Sharp.Rosenthal

theorem law_prob (hf : Density f) : IsProbabilityMeasure (velocityLaw f) := by
  constructor
  rw [velocityLaw,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf.integrable (ae_of_all _ hf.nonneg),
    hf.mass,ENNReal.ofReal_one]

theorem law_read (hf : Density f) (ξ : Velocity → ℝ) :
    (∫ v, ξ v ∂velocityLaw f) = read f ξ := by
  rw [velocityLaw,integral_withDensity_eq_integral_toReal_smul₀
    hf.integrable.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with v
  rw [ENNReal.toReal_ofReal (hf.nonneg v),smul_eq_mul,mul_comm]

theorem product_law (hf : Density f) (N : ℕ) :
    ParticleFisher.law (tensorDensity (N := N) f) =
      Measure.pi (fun _ : Fin N => velocityLaw f) := by
  haveI := law_prob hf
  refine (Measure.pi_eq ?_).symm
  intro s hs
  have ht := MeasurableSet.univ_pi hs
  rw [ParticleFisher.law,withDensity_apply _ ht,
    ← ofReal_integral_eq_lintegral_ofReal (tensorDensity_integrable hf.integrable).integrableOn
      (ae_of_all _ fun V => tensorDensity_nonneg hf.nonneg V),← integral_indicator ht]
  have he : (Set.univ.pi s).indicator (tensorDensity f) =
      fun V => ∏ i, (s i).indicator f (V i) := by
    funext V
    by_cases hx : V ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i hi =>
        (Set.indicator_of_mem (hx i (Set.mem_univ _)) f).symm
    rw [Set.indicator_of_notMem hx]
    simp only [Set.mem_pi,Set.mem_univ,forall_true_left,not_forall] at hx
    obtain ⟨i,hi⟩ := hx
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi f)).symm
  rw [he,integral_fintype_prod_volume_eq_prod (fun i => (s i).indicator f)]
  have hn (i : Fin N) : 0 ≤ ∫ x, (s i).indicator f x :=
    integral_nonneg (Set.indicator_nonneg fun x _ => hf.nonneg x)
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => hn i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [velocityLaw,withDensity_apply _ (hs i),
    integral_indicator (hs i),
    ofReal_integral_eq_lintegral_ofReal hf.integrable.integrableOn
      (ae_of_all _ fun v => hf.nonneg v)]

end Static
end Late
end FengWangKac.Boltzmann
