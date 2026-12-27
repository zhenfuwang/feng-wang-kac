import FengWangKac.BoltzmannUniformization

/-! # Supremum contraction and generator of the uniformized step -/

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

theorem Clock.gain_bound (h : Clock W L) (hb : ∀ p, ‖Φ₀ p‖ ≤ B) (p : Pair) :
    ‖gain W Φ₀ p‖ ≤ W.pair.frequency p * B := by
  have hi : Integrable (fun σ => W (p,σ)) surface := h.bounded.integrable p
  refine (norm_integral_le_of_norm_le (hi.mul_const B) (ae_of_all _ fun σ => ?_)).trans_eq ?_
  · rw [norm_mul,Real.norm_of_nonneg (W.nonneg _)]
    exact mul_le_mul_of_nonneg_left (hb _) (W.nonneg _)
  rw [integral_mul_const]
  rfl

theorem Clock.step_bound (h : Clock W L) (hb : ∀ p, ‖Φ₀ p‖ ≤ B) (p : Pair) :
    ‖step W L Φ₀ p‖ ≤ B := by
  rw [step,norm_mul,Real.norm_of_nonneg (inv_pos.mpr h.positive).le,inv_mul_eq_div,
    div_le_iff₀ h.positive]
  refine (norm_add_le _ _).trans ((add_le_add (b := hold W L p * B) ?_ (h.gain_bound hb p)).trans_eq ?_)
  · rw [norm_mul,Real.norm_of_nonneg (h.hold_nonneg p)]
    exact mul_le_mul_of_nonneg_left (hb p) (h.hold_nonneg p)
  · unfold hold
    ring

theorem Clock.step_formula (h : Clock W L) (hm : Measurable Φ₀)
    (hb : ∀ p, ‖Φ₀ p‖ ≤ B) (p : Pair) :
    W.pair.generator Φ₀ p = L * (step W L Φ₀ p - Φ₀ p) := by
  simp only [Jump.generator,Jump.move,Rate.pair_target,after]
  change (∫ σ, W (p,σ)*(Φ₀ (outgoing p σ)-Φ₀ p) ∂surface) = _
  simp_rw [mul_sub]
  have hi : Integrable (fun σ => W (p,σ)) surface := h.bounded.integrable p
  rw [integral_sub (h.gain_integrable hm hb p) (hi.mul_const _),integral_mul_const,
    step,← mul_assoc,mul_inv_cancel₀ h.positive.ne',one_mul,hold]
  change gain W Φ₀ p - W.pair.frequency p * Φ₀ p = _
  ring

theorem Clock.generator_bound (h : Clock W L) (hm : Measurable Φ₀)
    (hb : ∀ p, ‖Φ₀ p‖ ≤ B) (p : Pair) : ‖W.pair.generator Φ₀ p‖ ≤ 2*L*B := by
  rw [h.step_formula hm hb,norm_mul,Real.norm_of_nonneg h.positive.le]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add (h.step_bound hb p) (hb p))) h.positive.le).trans_eq ?_
  ring

theorem Clock.rate_integrable (h : Clock W L) [IsFiniteMeasure π₀] :
    Integrable (fun z => W z) (π₀.prod surface) := by
  apply (integrable_prod_iff W.measurable.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ h.bounded.integrable,?_⟩
  simp only [Real.norm_of_nonneg (W.nonneg _)]
  change Integrable W.pair.frequency π₀
  exact Integrable.of_bound W.pair.frequency_meas.aestronglyMeasurable L
    (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (W.pair.frequency_nonneg p)]; exact h.bounded.bound p)

end Uniformization

end FengWangKac.Boltzmann
