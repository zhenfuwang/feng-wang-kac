import FengWangKac.BoltzmannFourier
import FengWangKac.BoltzmannMeasureDuhamel

/-! # Bobylev's identity for arbitrary cutoff Maxwell measure solutions -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p q : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open Sums
variable {P Q : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}

def splitProduct (F G : Velocity → ℂ) (ξ : Velocity) (σ : Direction) :=
  F (splitFreq ξ σ).1 * G (splitFreq ξ σ).2

def transformedGain (b : Angular) (F G : Velocity → ℂ) (ξ : Velocity) :=
  ∫ σ, splitProduct F G ξ σ ∂angleLaw b (incoming (ξ,0))

theorem fourier_continuous [IsFiniteMeasure μ] : Continuous (fourier μ) := by
  unfold fourier
  apply continuous_of_dominated (bound := fun _ => 1)
  · exact fun ξ => (continuous_wave ξ).aestronglyMeasurable
  · exact fun ξ => ae_of_all _ fun v => (wave_norm ξ v).le
  · exact integrable_const _
  · filter_upwards with v
    unfold wave phase
    fun_prop

theorem split_continuous (ξ : Velocity) : Continuous (splitFreq ξ) :=
  continuous_outgoing_right (ξ,0)

theorem fourier_gain [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hb : b.Cutoff) (ξ : Velocity) :
    fourier (gainLaw b μ ν) ξ = transformedGain b (fourier μ) (fourier ν) ξ := by
  let e := incoming (ξ,0)
  let Φ := fun (p : Pair) σ =>
    wave (splitFreq ξ σ).1 p.1 * wave (splitFreq ξ σ).2 p.2
  haveI := angleLaw_prob hb e
  haveI := gainLaw_prob (μ := μ) (ν := ν) hb
  have hi : Integrable (Function.uncurry Φ) ((μ.prod ν).prod (angleLaw b e)) := by
    have hc : Continuous (Function.uncurry Φ) := by
      have h := split_continuous ξ
      unfold Function.uncurry Φ wave phase
      fun_prop
    refine Integrable.of_bound hc.aestronglyMeasurable 1 (ae_of_all _ fun z => ?_)
    simp only [Function.uncurry,Φ,norm_mul,wave_norm,mul_one,le_refl]
  rw [fourier,integral_gainLaw hb (integrable_wave _)]
  refine (integral_congr_ae (ae_of_all _ fun p => wave_gain hb ξ p)).trans ?_
  refine (integral_integral_swap hi).trans ?_
  exact integral_congr_ae (ae_of_all _ fun σ =>
    integral_prod_mul (wave (splitFreq ξ σ).1) (wave (splitFreq ξ σ).2))

theorem MeasureEquation.bobylev (h : MeasureEquation b m) (hb : b.Cutoff)
    (ht : 0 ≤ t) (ξ : Velocity) :
    HasDerivWithinAt (fun s => fourier (m s) ξ)
      (b.mass • (transformedGain b (fourier (m t)) (fourier (m t)) ξ - fourier (m t) ξ))
        (Ici 0) t := by
  haveI := h.prob 0 le_rfl
  haveI := h.prob t ht
  rw [← fourier_gain hb,h.eq_wild hb ht]
  refine (wild_equation hb (continuous_wave ξ).measurable
    (fun v => (wave_norm ξ v).le) ht).congr ?_ ?_
  · intro s hs
    rw [h.eq_wild hb hs]
    rfl
  rw [h.eq_wild hb ht]
  rfl

end FengWangKac.Boltzmann
