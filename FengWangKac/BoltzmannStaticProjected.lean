import FengWangKac.BoltzmannStaticMixture

/-! # Predicting a selected test by a block of unrevealed labels -/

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

def payment (ι : Fin k₁ ↪ Fin n) (P : Configuration k₁ → ℝ) (F : Configuration n → ℝ) :=
  ∫ V, P (V ∘ ι) * F V

theorem projected_mean (hs : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity g))
    (hg : PositiveDensity g) (hn : 1 ≤ n) (he : site hn F =ᵐ[volume] f)
    (hξ : Comparison.UnitTest ξ) (ι : Fin k₁ ↪ Fin n) (hk : 0 < k₁) :
    payment ι (Boltzmann.sampleMean ξ) F = read f ξ := by
  have ha (i : Fin k₁) : Integrable (fun V => ξ (V (ι i)) * F V) :=
    hF.integrable_left.bdd_mul (hξ.meas.comp (measurable_pi_apply (ι i))).aestronglyMeasurable
      ⟨1,fun _ => hξ.abs_le _⟩
  have hb (i : Fin k₁) : (∫ V, ξ (V (ι i)) * F V) = read f ξ := by
    rw [show (∫ V, ξ (V (ι i)) * F V) = marginalMean F (ι i) ξ by
      simp only [marginalMean,mul_comm]]
    rw [(site_test hs hF hg hn (ι i) hξ.meas).2]
    exact integral_congr_ae (he.mono fun _ h => by dsimp; rw [h,mul_comm])
  simp only [payment,Boltzmann.sampleMean,sampleSum,Function.comp_apply,
    mul_assoc,Finset.sum_mul,integral_const_mul]
  rw [integral_finset_sum _ (fun i _ => ha i)]
  simp only [hb,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (by positivity) _

theorem Menu.predict (hT : Menu T₁) (hs : ExchangeableDensity F)
    (hF : EntropyPair F (tensorDensity g)) (hg : PositiveDensity g)
    (hn : 1 ≤ n) (he : site hn F =ᵐ[volume] f) (hh : Density h)
    (hξ : ξ ∈ T₁) (ι : Fin k₁ ↪ Fin n) (hk : 0 < k₁) :
    read f ξ - read h ξ ≤ payment ι (hT.response h) F := by
  have ht := hT.unit ξ hξ
  have hm : Measurable (fun V : Configuration n => V ∘ ι) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply _
  have hi : Integrable (fun V => Boltzmann.sampleMean ξ (V ∘ ι) * F V) := by
    refine hF.integrable_left.bdd_mul
      ((measurable_sampleMean ht.meas).comp hm).aestronglyMeasurable ⟨1,fun V => ?_⟩
    refine (Real.norm_of_nonneg ?_).le.trans (sample_le ht _)
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => (ht.range _).1)
  have hj : Integrable (fun V => hT.response h (V ∘ ι) * F V) :=
    hF.integrable_left.bdd_mul ((hT.meas _ _).comp hm).aestronglyMeasurable
      ⟨1,fun _ => hT.bound hh _⟩
  rw [← projected_mean hs hF hg hn he ht ι hk,payment,payment]
  have hc := hF.integrable_left.const_mul (read h ξ)
  have hd : read h ξ = ∫ V, read h ξ * F V := by rw [integral_const_mul,hF.mass,mul_one]
  rw [hd,← integral_sub hi hc]
  refine integral_mono_ae (hi.sub hc) hj ?_
  filter_upwards [hF.nonneg] with V hv
  exact (sub_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (hT.le hξ h _) hv)

end Static
end Late
end FengWangKac.Boltzmann
