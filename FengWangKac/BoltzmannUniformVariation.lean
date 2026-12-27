import FengWangKac.BoltzmannUniformEquation

/-! # Total variation estimates for the bounded-rate evolution -/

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

namespace Uniformization
variable {Φ₀ : Pair → ℝ} {ρ₁ ρ₂ : Measure Pair} {m₁ : ℕ → Measure Velocity}
variable {curve curve' : ℝ → Measure Velocity} {ι : Type*} {weights : ι → ℝ} {laws : ι → Measure Velocity}

theorem pair_distance [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : VariationBound μ ν A)
    (hm : Measurable Φ₀) (hb : ∀ p, ‖Φ₀ p‖ ≤ 1) :
    (∫ p, Φ₀ p ∂μ.prod μ) - ∫ p, Φ₀ p ∂ν.prod ν ≤ 2*A := by
  have hi (ρ : Measure Pair) [IsFiniteMeasure ρ] : Integrable Φ₀ ρ :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ hb)
  have h₁ : (∫ p, Φ₀ p ∂μ.prod μ) - ∫ p, Φ₀ p ∂ν.prod μ ≤ A := by
    rw [integral_prod _ (hi _),integral_prod _ (hi _)]
    exact h _ hm.stronglyMeasurable.integral_prod_right'.measurable
      (fun v => prob_integral_bound (fun w => hb (v,w)))
  have h₂ : (∫ p, Φ₀ p ∂ν.prod μ) - ∫ p, Φ₀ p ∂ν.prod ν ≤ A := by
    rw [integral_prod_symm _ (hi _),integral_prod_symm _ (hi _)]
    exact h _ hm.stronglyMeasurable.integral_prod_left'.measurable
      (fun w => prob_integral_bound (fun v => hb (v,w)))
  linarith only [h₁,h₂]

theorem Clock.update_distance (hb : Clock W L) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : VariationBound μ ν A) : VariationBound (update W L μ μ) (update W L ν ν) (2*A) := by
  intro f hm hu
  rw [hb.update_integral hm hu,hb.update_integral hm hu]
  exact pair_distance h (step_meas W L (hm.comp measurable_fst)) (hb.step_bound (fun _ => hu _))

theorem Equation.variation (h : Equation W curve) (hb : Clock W L) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    VariationBound (curve t) (curve s) (2*L*‖t-s‖) := by
  intro P hP hu
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (convex_Ici (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => meanTest (curve r) P)
    (f' := fun r => L*(meanTest (update W L (curve r) (curve r)) P - meanTest (curve r) P))
    (C := 2*L) (h.derivative hb ⟨P,hP,hu⟩) ?_ hs ht
  intro r hr
  haveI := h.prob r hr
  haveI := Clock.update_prob (μ := curve r) (ν := curve r) hb
  have h₁ : ‖meanTest (update W L (curve r) (curve r)) P‖ ≤ 1 := prob_integral_bound hu
  have h₂ : ‖meanTest (curve r) P‖ ≤ 1 := prob_integral_bound hu
  rw [norm_mul,Real.norm_of_nonneg hb.positive.le,mul_comm 2]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    ((add_le_add h₁ h₂).trans_eq (by norm_num))) hb.positive.le

end Uniformization

end FengWangKac.Boltzmann
