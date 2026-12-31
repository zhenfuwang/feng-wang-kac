import FengWangKac.BoltzmannPredictFisher

/-! # Representatives and tests for the next single-site density -/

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

theorem site_test (hs : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity f))
    (hf : PositiveDensity f) (hn : 1 ≤ n) (i : Fin n) (hψ : Measurable ψ) :
    (Integrable (fun V => F V * ψ (V i)) ↔ Integrable (fun v => site hn F v * ψ v)) ∧
    marginalMean F i ψ = ∫ v, site hn F v * ψ v := by
  let ι : Fin 1 ↪ Fin n := ⟨fun _ => i,fun _ _ _ => Subsingleton.elim _ _⟩
  let P := fun X : Configuration 1 => ψ (X 0)
  have he := selection_test hf hF hs hn ι (show Measurable P from hψ.comp (measurable_pi_apply 0))
  have h₁ := single_preserving.integrable_comp_emb single.measurableEmbedding
    (g := fun X => P X * marginalDensity hn F X)
  have h₂ := single_preserving.integral_comp' (fun X => P X * marginalDensity hn F X)
  rw [← h₁,← h₂] at he
  change (Integrable (fun V => ψ (V i) * F V) ↔ Integrable (fun v => ψ v * site hn F v)) ∧
    (∫ V, ψ (V i) * F V) = ∫ v, ψ v * site hn F v at he
  simp_rw [mul_comm (ψ _)] at he
  exact he

theorem site_entropy (hn : 1 ≤ n) (F : Configuration n → ℝ) (f : Velocity → ℝ) :
    velocityEntropy (site hn F) f = blockD F f 1 := by
  rw [blockD_eq hn,totalEntropy,← single_preserving.integral_comp']
  simp only [entropyDensity,velocityEntropy,site,single_product]

theorem site_profile (h : Profile F hf q₁ q₂) (hs : ExchangeableDensity F)
    (hn : 1 ≤ n) (i : Fin n) : site hn F =ᵐ[volume] singleDensity f q₁ := by
  have hi : Integrable (site hn F) :=
    single_preserving.integrable_comp_of_integrable (h.particle.marginal hf hn).integrable_left
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hi h.single_int fun S hS _ => ?_
  let P := S.indicator (fun _ => (1:ℝ))
  have hp : Measurable P := measurable_const.indicator hS
  have he := (site_test hs h.particle hf hn i hp).2.symm.trans (h.single_test i hp).2
  have hu (g : Velocity → ℝ) : (∫ v, g v * P v) = ∫ v in S, g v := by
    rw [← integral_indicator hS]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    by_cases hv : v ∈ S <;> simp [P,hv]
  rwa [hu,hu] at he

theorem site_rep (hF : EntropyPair F (tensorDensity f))
    (hf : PositiveDensity f) (hn : 1 ≤ n) :
    ∃ q, Viscosity.Density q ∧ site hn F =ᵐ[volume] q := by
  have hl := hF.marginal hf hn
  have hp : ∀ᵐ v ∂volume, 0 ≤ site hn F v :=
    single_preserving.quasiMeasurePreserving.ae hl.nonneg
  have hi : Integrable (site hn F) := single_preserving.integrable_comp_of_integrable hl.integrable_left
  let q v := max 0 (hi.aemeasurable.mk (site hn F) v)
  have he : site hn F =ᵐ[volume] q := by
    filter_upwards [hp,hi.aemeasurable.ae_eq_mk] with v hv he
    simp only [q,← he,max_eq_right hv]
  refine ⟨q,⟨measurable_const.max hi.aemeasurable.measurable_mk,fun _ => le_max_left _ _,
    hi.congr he,?_⟩,he⟩
  exact (integral_congr_ae he.symm).trans ((single_preserving.integral_comp' _).trans hl.mass)

end Late
end FengWangKac.Boltzmann
