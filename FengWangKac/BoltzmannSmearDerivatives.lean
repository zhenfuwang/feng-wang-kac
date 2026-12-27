import FengWangKac.BoltzmannThermalEnvelope
import FengWangKac.BoltzmannWildDensity

/-! # Gaussian envelopes for the first two spatial derivatives uniformly over all cutoff times -/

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
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
open InnerProductSpace
variable {a' : ℝ}

structure GaussianC2 (f : Velocity → ℝ) (C D : ℝ) : Prop where
  nonneg : 0 ≤ C
  decay : 0 < D
  smooth : ContDiff ℝ 2 f
  value : ∀ v, ‖f v‖ ≤ bell C D v
  first : ∀ v, ‖fderiv ℝ f v‖ ≤ bell C D v
  second : ∀ v, ‖fderiv ℝ (fderiv ℝ f) v‖ ≤ bell C D v

theorem GaussianC2.test (h : GaussianC2 f C D) : TestBound f C := by
  have he (v : Velocity) : bell C D v ≤ C := mul_le_of_le_one_right h.nonneg
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h.decay.le)
      (sq_nonneg _)))
  exact ⟨h.nonneg,h.smooth,fun v => (h.value v).trans (he v),
    fun v => (h.first v).trans (he v),fun v => (h.second v).trans (he v)⟩

open ShortHeat

theorem smear_translate (a : ℝ) (μ : Measure Velocity) :
    smear a μ = translateIntegral μ (thermal a 0) := by
  funext v
  simp only [translateIntegral,smear,thermal,sub_zero]

variable [IsProbabilityMeasure μ]

theorem LaplaceBound.translate_bound (h : LaplaceBound μ τ) (ha : 0 < a)
    (ht : 0 ≤ τ) (ha' : a < a') (hφ : ∀ z, ‖φ z‖ ≤ major (a/2) z) (v : Velocity) :
    ‖translateIntegral μ φ v‖ ≤
      bell (heatRatio a a' * thermalScale a') (1/(2*(a'+τ))) v := by
  have hr := (heatRatio_pos ha ha').le
  have hh := ha.trans ha'
  refine (norm_integral_le_of_norm_le
    ((thermal_input_integrable (μ := μ) hh v).const_mul (heatRatio a a'))
    (ae_of_all _ fun w => (hφ (v-w)).trans (thermal_wider ha ha' v w))).trans ?_
  rw [integral_const_mul,bell,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.smear_upper hh ht v) hr

theorem LaplaceBound.smear_derivatives (h : LaplaceBound μ τ) (ha : 0 < a)
    (ht : 0 ≤ τ) (hB : a+τ < B') :
    GaussianC2 (Boltzmann.smear a μ) (heatRatio a (B'-τ)*thermalScale (B'-τ)) (1/(2*B')) := by
  let w := B'-τ
  have hw : a < w := lt_sub_iff_add_lt.mpr hB
  have hh := thermal_test ha
  have hs := half_pos ha
  have hp := (add_pos_of_pos_of_nonneg ha ht).trans hB
  rw [smear_translate]
  refine ⟨(mul_pos (heatRatio_pos ha hw) (thermalScale_pos (ha.trans hw))).le,
    by positivity,hh.translate_smooth,?_,?_,?_⟩
  · intro v
    rw [thermal_kernel ha]
    simpa only [w,sub_add_cancel] using h.translate_bound ha ht hw (kernel_major hs) v
  · intro v
    rw [hh.translate_first,thermal_kernel ha]
    simpa only [w,sub_add_cancel] using h.translate_bound ha ht hw (kernel_derivative_major hs) v
  intro v
  rw [hh.translate_second,thermal_kernel ha]
  simpa only [w,sub_add_cancel] using h.translate_bound ha ht hw (kernel_second_major hs) v

theorem wildDensity_derivatives (hb : b.Cutoff) (ha : 0 < a) (ht : 0 ≤ τ)
    (hμ : LaplaceBound μ τ) (hB : a+τ < B') (hs : 0 ≤ s) :
    GaussianC2 (wildDensity b a μ s) (heatRatio a (B'-τ)*thermalScale (B'-τ)) (1/(2*B')) := by
  haveI := wild_prob (μ := μ) hb hs
  rw [wildDensity,smearCurve_eq _ _ hs]
  exact (hμ.wild hb hs).smear_derivatives ha ht hB

end FengWangKac.Boltzmann
