import FengWangKac.BoltzmannUniformTrial

/-! # Conservation of mass and the one-particle update -/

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

theorem Clock.step_one (h : Clock W L) (p : Pair) : step W L (fun _ => 1) p = 1 := by
  have hg : gain W (fun _ => 1) p = W.pair.frequency p := by
    unfold gain
    simp only [mul_one]
    rfl
  rw [step,hg,hold,mul_one,sub_add_cancel,inv_mul_cancel₀ h.positive.ne']

theorem Clock.trial_prob (h : Clock W L) [IsProbabilityMeasure π₀] :
    IsProbabilityMeasure (trial W L π₀) := by
  haveI := h.trial_finite (π₀ := π₀)
  have he := h.trial_integral (π₀ := π₀) (Φ₀ := fun _ => 1) measurable_const
    (fun _ => (norm_one (α := ℝ)).le)
  simp only [h.step_one,integral_const,smul_eq_mul,mul_one,measureReal_univ_eq_one] at he
  refine ⟨?_⟩
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ univ),← Measure.real,he,ENNReal.ofReal_one]

theorem Clock.update_prob (h : Clock W L) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (update W L μ ν) := by
  haveI := h.trial_prob (π₀ := μ.prod ν)
  exact Measure.isProbabilityMeasure_map measurable_fst.aemeasurable

theorem Clock.update_integral (h : Clock W L) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : Measurable f) (hb : ∀ v, ‖f v‖ ≤ B) :
    (∫ v, f v ∂update W L μ ν) = ∫ p, step W L (fun q => f q.1) p ∂μ.prod ν := by
  rw [update,integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable]
  exact h.trial_integral (hm.comp measurable_fst) (fun _ => hb _)

theorem Clock.mixed (h : Clock W L) (hd : ∀ i, 0 ≤ weights i) (hs : HasSum weights 1)
    (hp : ∀ i, IsProbabilityMeasure (laws i)) (hm : Measurable f) (hb : ∀ v, ‖f v‖ ≤ B) :
    (∫ v, f v ∂update W L (mixture weights laws) (mixture weights laws)) =
      ∑' i, ∑' j, (weights i*weights j) • ∫ v, f v ∂update W L (laws i) (laws j) := by
  haveI := mixture_prob hd hs hp
  rw [h.update_integral hm hb,mixture_prod_integral hd hs hp
    (step_meas W L (Φ₀ := fun q => f q.1) (hm.comp measurable_fst)) (h.step_bound (fun _ => hb _))]
  refine tsum_congr fun i => tsum_congr fun j => ?_
  haveI := hp i
  haveI := hp j
  rw [h.update_integral hm hb]

end Uniformization

end FengWangKac.Boltzmann
