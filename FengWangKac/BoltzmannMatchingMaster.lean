import FengWangKac.BoltzmannMatchingStep
import FengWangKac.BoltzmannBoundedTests

/-! # A lower bound for the expected matching drift, normalized per particle -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : Velocity → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}
variable {U' V' a' b' c' d' : Configuration n}
variable {P₁ P₂ : Pair → ℝ} {A₁ A₂ : Set Pair} {T₁ T₂ : ℝ} {x₀ y₀ z₀ : Velocity}
open scoped ContDiff
variable {H₁ H₂ H₃ : Set Velocity} {A₃ A₄ : Set Pair}

namespace Matching

theorem one_mark_integrable (hi : Integrable F) (hD : MeasurableSet H₁) (i : Fin n) :
    Integrable (fun V => F V * mark H₁ (V i)) := by
  have hm := (mark_meas hD).comp (measurable_pi_apply i (X := fun _ : Fin n => Velocity))
  simpa only [mul_comm] using hi.bdd_mul hm.aestronglyMeasurable
    ⟨1,fun V => (Real.norm_of_nonneg (mark_nonneg _ _)).le.trans (mark_le H₁ (V i))⟩

theorem Creates.expected_step (h : Creates W H₁ H₂ H₃ A₁ R a) (hw : W.pair.Bounded K)
    (hr : Remote H₁ A₁) (hm : MeasurableSet A₁) (hE : Symmetric A₁) (hR : 1 ≤ R)
    (hD : MeasurableSet H₁) (hp : MeasurableSet H₂) (hq : MeasurableSet H₃)
    (hi : Integrable F) (he : ExchangeableDensity F) (hn : ∀ᵐ V ∂volume, 0 ≤ F V)
    (hij : i < j) :
    let U := expectation F (sampleMean (mark H₁))
    a * expectation F (fun V => inputs H₂ H₃ (extract i j V)) - 2*K*(U+U) ≤
      ∫ V, F V * step W i j (observable R A₁) V := by
  intro U
  have hv := inputs_integrable hi hp hq i j
  have hu (k : Fin n) := one_mark_integrable hi hD k
  have hu' (k : Fin n) : U = ∫ V, F V * mark H₁ (V k) := (sampleMean_marginal he (hu k)).2
  have ht := step_test_integrable hw hi (observable_meas hm R).aestronglyMeasurable
    (observable_norm hm R) hij.ne
  have hz := integral_mono_ae ((hv.const_mul a).sub' (((hu i).add'' (hu j)).const_mul (2*K))) ht
  rw [integral_sub (hv.const_mul a) (((hu i).add'' (hu j)).const_mul (2*K)),
    integral_const_mul,integral_const_mul,integral_add (hu i) (hu j),← hu' i,← hu' j] at hz
  apply hz
  filter_upwards [hn] with V hV
  have hs := mul_le_mul_of_nonneg_left (h.step_lower hw hr hm hE hR hij V) hV
  linarith only [hs]

theorem half_pairs (hn : 2 ≤ n) (d : ℝ) :
    normalization n * pairs (fun _ _ : Fin n => d) = d/2 := by
  have he := normalized_projection hn (fun _ => d/2) (0 : Configuration n)
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simpa only [add_halves,sampleMean,sampleSum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,inv_mul_cancel_left₀ hn'] using he

theorem Creates.expected_master (h : Creates W H₁ H₂ H₃ A₁ R a) (hw : W.pair.Bounded K)
    (hr : Remote H₁ A₁) (hm : MeasurableSet A₁) (hE : Symmetric A₁) (hR : 1 ≤ R)
    (hD : MeasurableSet H₁) (hp : MeasurableSet H₂) (hq : MeasurableSet H₃)
    (hf : PositiveDensity f) (he : ExchangeableDensity F)
    (hF : EntropyPair F (tensorDensity f)) (hn : 2 ≤ n) :
    a/2 * ((∫ v in H₂, f v)*(∫ w in H₃, f w) - √(4*normalizedEntropy F (tensorDensity f))) -
      2*K*expectation F (sampleMean (mark H₁)) ≤
      (n:ℝ)⁻¹ * expectation F (master W (observable R A₁)) := by
  let U := expectation F (sampleMean (mark H₁))
  let P := (∫ v in H₂, f v)*(∫ w in H₃, f w) - √(4*normalizedEntropy F (tensorDensity f))
  have ht {i j : Fin n} (hij : i ≠ j) := step_test_integrable hw hF.integrable_left
    (observable_meas hm R).aestronglyMeasurable (observable_norm hm R) hij
  change a/2*P - 2*K*U ≤ _
  rw [show a/2*P - 2*K*U = (a*P - 2*K*(U+U))/2 by ring,← half_pairs hn,
    expectation,pairing_formula W _ _ (fun _ _ hij => ht hij),← mul_assoc]
  refine mul_le_mul_of_nonneg_left (pairs_mono fun i j hij => ?_) (normalization_pos hn).le
  exact (sub_le_sub (mul_le_mul_of_nonneg_left (inputs_lower hf he hF hn hij.ne hp hq)
    h.positive) le_rfl).trans
      (h.expected_step hw hr hm hE hR hD hp hq hF.integrable_left he hF.nonneg hij)

end Matching

end FengWangKac.Boltzmann
