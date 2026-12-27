import FengWangKac.BoltzmannThermalSemigroup

/-! # Gaussian envelopes for the departure from thermal equilibrium -/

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
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open Sums
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}

variable {g' : Velocity → ℝ}

theorem GaussianC2.sub (hf : GaussianC2 f C D) (hg : GaussianC2 g' A D) :
    GaussianC2 (f-g') (C+A) D := by
  have he : fderiv ℝ (f-g') = fderiv ℝ f - fderiv ℝ g' := funext fun v =>
    fderiv_sub (hf.smooth.differentiable (by norm_num) v)
      (hg.smooth.differentiable (by norm_num) v)
  have hb (v : Velocity) : bell C D v + bell A D v = bell (C+A) D v := by
    rw [bell,bell,bell,add_mul]
  refine ⟨add_nonneg hf.nonneg hg.nonneg,hf.decay,hf.smooth.sub hg.smooth,?_,?_,?_⟩
  · intro v
    exact (norm_sub_le _ _).trans ((add_le_add (hf.value v) (hg.value v)).trans_eq (hb v))
  · intro v
    rw [he,Pi.sub_apply]
    exact (norm_sub_le _ _).trans ((add_le_add (hf.first v) (hg.first v)).trans_eq (hb v))
  intro v
  rw [he,fderiv_sub ((hf.smooth.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl v)
    ((hg.smooth.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl v)]
  refine (norm_sub_le (fderiv ℝ (fderiv ℝ f) v) (fderiv ℝ (fderiv ℝ g') v)).trans ?_
  exact (add_le_add (hf.second v) (hg.second v)).trans_eq (hb v)

def envelopeAmplitude (a τ B : ℝ) :=
  heatRatio a (B-τ)*thermalScale (B-τ) +
  heatRatio (a/2) (B-(a/2+τ))*thermalScale (B-(a/2+τ))

theorem equilibrium_derivatives (ha : 0 < a) (hc : 0 ≤ c) (hu : c ≤ τ)
    (hB : a+τ < B) :
    GaussianC2 (thermal (a+c) 0)
      (heatRatio (a/2) (B-(a/2+τ))*thermalScale (B-(a/2+τ))) (1/(2*B)) := by
  have hh := half_pos ha
  have ht := hc.trans hu
  have he := thermal_derivatives hh (show 0 ≤ a/2+τ by positivity)
    (add_pos_of_pos_of_nonneg hh hc) (add_le_add le_rfl hu) (B' := B) (by linarith)
  rwa [show a/2+(a/2+c) = a+c by ring] at he

theorem wildDensity_envelope [IsProbabilityMeasure μ] (h : LaplaceBound μ τ)
    (hb : b.Cutoff) (ha : 0 < a) (ht : 0 ≤ t) (hB : a+τ < B) :
    GaussianC2 (wildDensity b a μ t - thermal (a+temperature μ) 0)
      (envelopeAmplitude a τ B) (1/(2*B)) :=
  (wildDensity_derivatives hb ha h.nonnegative h hB ht).sub
    (equilibrium_derivatives ha (temperature_nonneg μ) h.temperature_le hB)

end FengWangKac.Boltzmann
