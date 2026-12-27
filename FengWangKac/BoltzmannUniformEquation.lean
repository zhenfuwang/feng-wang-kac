import FengWangKac.BoltzmannUniformDerivative

/-! # Solving the nonlinear collision equation for all bounded measurable tests -/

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

def drift (W : Rate) (f : Velocity → ℝ) (μ : Measure Velocity) :=
  ∫ p, W.pair.generator (fun q => f q.1) p ∂μ.prod μ

theorem Clock.drift_eq (h : Clock W L) [IsProbabilityMeasure μ]
    (hm : Measurable f) (hb : ∀ v, ‖f v‖ ≤ B) :
    drift W f μ = L*(meanTest (update W L μ μ) f - meanTest μ f) := by
  let P (q : Pair) := f q.1
  have hp : Measurable P := hm.comp measurable_fst
  have hu : ∀ q, ‖P q‖ ≤ B := fun _ => hb _
  have hi : Integrable P (μ.prod μ) := Integrable.of_bound hp.aestronglyMeasurable B
    (ae_of_all _ hu)
  have hj : Integrable (step W L P) (μ.prod μ) := Integrable.of_bound
    (step_meas W L hp).aestronglyMeasurable B (ae_of_all _ (h.step_bound hu))
  change (∫ p, W.pair.generator P p ∂μ.prod μ) = _
  simp_rw [h.step_formula hp hu]
  rw [integral_const_mul,integral_sub hj hi,meanTest,meanTest,h.update_integral hm hb]
  unfold P
  rw [integral_fun_fst,measureReal_univ_eq_one,one_smul]

structure Equation (W : Rate) (curve : ℝ → Measure Velocity) : Prop where
  prob : ∀ t, 0 ≤ t → IsProbabilityMeasure (curve t)
  weak : ∀ (f : Velocity → ℝ) (B : ℝ), Measurable f → (∀ v, ‖f v‖ ≤ B) →
    ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => meanTest (curve s) f)
      (drift W f (curve t)) (Ici 0) t

theorem trajectory_solves (h : Clock W L) [IsProbabilityMeasure μ] :
    Equation W (trajectory W L μ) := by
  refine ⟨fun _ ht => trajectory_prob h ht,?_⟩
  intro f B hm hb t ht
  haveI := trajectory_prob (μ := μ) h ht
  rw [h.drift_eq hm hb]
  exact trajectory_derivative h hm hb ht

theorem Equation.derivative (e : Equation W curve) (h : Clock W L) (P : UnitTest)
    (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => meanTest (curve s) P.val)
      (L*(meanTest (update W L (curve t) (curve t)) P.val - meanTest (curve t) P.val))
      (Ici 0) t := by
  haveI := e.prob t ht
  rw [← h.drift_eq P.property.1 P.property.2]
  exact e.weak _ _ P.property.1 P.property.2 t ht

theorem Equation.continuous (e : Equation W curve) (P : UnitTest) :
    ContinuousOn (fun s => meanTest (curve s) P.val) (Ici 0) :=
  fun _ ht => (e.weak _ _ P.property.1 P.property.2 _ ht).continuousWithinAt

end Uniformization

end FengWangKac.Boltzmann
