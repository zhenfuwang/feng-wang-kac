import FengWangKac.BoltzmannMatchingRare
import FengWangKac.SharpLowerPair
import FengWangKac.NormalizedMarginal

/-! # A two-label Pinsker estimate for the incoming packet frequencies -/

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

def inputs (P Q : Set Velocity) (p : Pair) := mark P p.1 * mark Q p.2

theorem inputs_meas (hp : MeasurableSet H₂) (hq : MeasurableSet H₃) :
    Measurable (inputs H₂ H₃) :=
  ((mark_meas hp).comp measurable_fst).mul ((mark_meas hq).comp measurable_snd)

theorem inputs_norm (P Q : Set Velocity) (p : Pair) : ‖inputs P Q p‖ ≤ 1 := by
  rw [inputs,Real.norm_of_nonneg (mul_nonneg (mark_nonneg _ _) (mark_nonneg _ _))]
  exact (mul_le_of_le_one_right (mark_nonneg _ _) (mark_le _ _)).trans (mark_le _ _)

theorem inputs_integrable (hi : Integrable F) (hp : MeasurableSet H₂) (hq : MeasurableSet H₃)
    (i j : Fin n) :
    Integrable (fun V => F V * inputs H₂ H₃ (extract i j V)) := by
  have hm := (inputs_meas hp hq).comp (continuous_extract i j).measurable
  simpa only [mul_comm] using hi.bdd_mul hm.aestronglyMeasurable
    ⟨1,fun X => inputs_norm _ _ (extract i j X)⟩

theorem mark_probability (hf : PositiveDensity f) (hp : MeasurableSet H₂) :
    (∫ v, mark H₂ v ∂(hf.law : Measure Velocity)) = ∫ v in H₂, f v := by
  rw [PositiveDensity.integral_law,← integral_indicator hp]
  exact integral_congr_ae (ae_of_all _ fun v => by
    by_cases h : v ∈ H₂ <;> simp [mark,h])

theorem inputs_product (hf : PositiveDensity f) (hp : MeasurableSet H₂) (hq : MeasurableSet H₃) :
    (∫ V : Configuration 2, tensorDensity f V * Lower.two (inputs H₂ H₃) V) =
      (∫ v in H₂, f v)*(∫ w in H₃, f w) := by
  have he := (Lower.product_test hf
    (pair_law (show (0 : Fin 2) ≠ 1 by decide) (hf.law : Measure Velocity))
    (inputs_meas hp hq)).2
  refine he.trans ?_
  rw [← mark_probability hf hp,← mark_probability hf hq]
  exact integral_prod_mul (mark H₂) (mark H₃)

theorem inputs_lower (hf : PositiveDensity f) (he : ExchangeableDensity F)
    (hF : EntropyPair F (tensorDensity f)) (hn : 2 ≤ n) (hij : i ≠ j)
    (hp : MeasurableSet H₂) (hq : MeasurableSet H₃) :
    (∫ v in H₂, f v)*(∫ w in H₃, f w) - √(4*normalizedEntropy F (tensorDensity f)) ≤
      expectation F (fun V => inputs H₂ H₃ (extract i j V)) := by
  let G := marginalDensity hn F
  let H := tensorDensity (N := 2) f
  let J := Lower.two (inputs H₂ H₃)
  obtain ⟨hu,hv⟩ := Lower.marginal_test hf hF he hn (Lower.select hij)
    (Lower.two_meas (inputs_meas hp hq))
  have hi : Integrable (fun X => G X * J X) :=
    hu.mp (inputs_integrable hF.integrable_left hp hq i j)
  have hj : Integrable (fun X => H X * J X) :=
    inputs_integrable (tensorDensity_integrable hf.integrable) hp hq 0 1
  have hs : (∫ X, |G X-H X|) ≤ √(4*normalizedEntropy F (tensorDensity f)) := by
    simpa only [Nat.cast_ofNat,show (2:ℝ)*2 = 4 by norm_num] using
      he.sharp_pinsker hF hf (by decide) hn
  rw [← inputs_product hf hp hq,sub_le_comm]
  change (∫ X, H X * J X) - (∫ V, F V * J (V ∘ Lower.select hij)) ≤ _
  rw [hv,← integral_sub hj hi]
  refine le_trans (le_abs_self _) ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    (((hF.marginal hf hn).integrable_left.sub' (tensorDensity_integrable hf.integrable)).abs)
      ?_).trans hs
  filter_upwards with X
  change ‖H X * J X - G X * J X‖ ≤ |G X - H X|
  rw [← sub_mul,norm_mul,Real.norm_eq_abs,abs_sub_comm]
  exact mul_le_of_le_one_right (abs_nonneg _) (inputs_norm _ _ _)

end Matching

end FengWangKac.Boltzmann
