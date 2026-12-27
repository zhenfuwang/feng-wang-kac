import FengWangKac.BoltzmannUniformStep

/-! # The transition law for a bounded pair collision with holding -/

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

def weighted {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) (F : Ω → ℝ) :=
  ρ.withDensity (fun x => ENNReal.ofReal (F x))

theorem weighted_finite {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {F : Ω → ℝ}
    (hi : Integrable F ρ) (hp : ∀ x, 0 ≤ F x) : IsFiniteMeasure (weighted ρ F) := by
  apply isFiniteMeasure_withDensity
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hp)]
  exact ENNReal.ofReal_ne_top

theorem weighted_integral {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {F : Ω → ℝ}
    (hm : Measurable F) (hp : ∀ x, 0 ≤ F x) (G : Ω → ℝ) :
    (∫ x, G x ∂weighted ρ F) = ∫ x, F x * G x ∂ρ := by
  rw [weighted,integral_withDensity_eq_integral_toReal_smul₀
    hm.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp _),smul_eq_mul]

def trial (W : Rate) (L : ℝ) (π₀ : Measure Pair) :=
  ENNReal.ofReal L⁻¹ •
    (weighted π₀ (hold W L) + (weighted (π₀.prod surface) W).map after)

def update (W : Rate) (L : ℝ) (μ ν : Measure Velocity) :=
  (trial W L (μ.prod ν)).map Prod.fst

theorem Clock.trial_finite (h : Clock W L) [IsFiniteMeasure π₀] :
    IsFiniteMeasure (trial W L π₀) := by
  haveI := weighted_finite (ρ := π₀) h.hold_integrable h.hold_nonneg
  haveI := weighted_finite (ρ := π₀.prod surface) h.rate_integrable W.nonneg
  refine ⟨?_⟩
  rw [trial,Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem Clock.trial_integral (h : Clock W L) [IsFiniteMeasure π₀] (hm : Measurable Φ₀)
    (hb : ∀ p, ‖Φ₀ p‖ ≤ B) :
    (∫ p, Φ₀ p ∂trial W L π₀) = ∫ p, step W L Φ₀ p ∂π₀ := by
  haveI := weighted_finite (ρ := π₀) h.hold_integrable h.hold_nonneg
  haveI := weighted_finite (ρ := π₀.prod surface) h.rate_integrable W.nonneg
  have hi (ρ : Measure Pair) [IsFiniteMeasure ρ] : Integrable Φ₀ ρ :=
    Integrable.of_bound hm.aestronglyMeasurable B (ae_of_all _ hb)
  have ha : Measurable after := continuous_outgoing.measurable
  have hj : Integrable (fun p => hold W L p*Φ₀ p) π₀ := by
    simpa only [mul_comm] using (h.hold_integrable (π₀ := π₀)).bdd_mul
      hm.aestronglyMeasurable ⟨B,hb⟩
  have hk : Integrable (fun z => W z*Φ₀ (after z)) (π₀.prod surface) := by
    simpa only [mul_comm,Function.comp_apply] using (h.rate_integrable (π₀ := π₀)).bdd_mul
      (hm.comp ha).aestronglyMeasurable ⟨B,fun _ => hb _⟩
  have hg : Integrable (gain W Φ₀) π₀ := hk.integral_prod_left
  rw [trial,integral_smul_measure,ENNReal.toReal_ofReal (inv_pos.mpr h.positive).le,smul_eq_mul,
    integral_add_measure (hi _) (hi _),integral_map ha.aemeasurable hm.aestronglyMeasurable,
    weighted_integral (hold_meas _ _) h.hold_nonneg,weighted_integral W.measurable W.nonneg,
    integral_prod _ hk]
  unfold step
  rw [integral_const_mul,integral_add hj hg]
  rfl

end Uniformization

end FengWangKac.Boltzmann
