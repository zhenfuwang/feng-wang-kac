import FengWangKac.BoltzmannFourierBarrier

/-! # Exponential control of the third-order Fourier error by the angular second moment -/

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

theorem cubic_barrier (hb : b.Cutoff) (hC : 8*cubicSource a τ ≤ C) (s : ℝ) (ξ : Velocity) :
    b.mass * (C * fourierDecay b s * (‖ξ‖^3 * (1-b.variance/4)) + 2*M) +
        b.betaTwo * cubicSource a τ * fourierDecay b s * ‖ξ‖^3 ≤
      C * (fourierDecay b s * (-(b.betaTwo/8))) * ‖ξ‖^3 +
        b.mass * (C * fourierDecay b s * ‖ξ‖^3) + 2*b.mass*M := by
  have he := mul_le_mul_of_nonneg_right hC
    (mul_nonneg (mul_nonneg b.second_pos.le (fourierDecay_pos b s).le) (pow_nonneg (norm_nonneg ξ) 3))
  rw [← hb.mass_variance] at he ⊢
  linarith only [he]

theorem MeasureEquation.cubic [IsProbabilityMeasure μ] (h : MeasureEquation b m)
    (hb : b.Cutoff) (ha : 0 < a) (hμ : LaplaceBound μ τ)
    (hC : 8*cubicSource a τ ≤ C)
    (h0 : ∀ ξ, ‖fourier (m 0) ξ - comparison b a μ 0 ξ‖ ≤ C * ‖ξ‖^3)
    (hT : 0 ≤ T) (ξ : Velocity) :
    ‖fourier (m T) ξ - comparison b a μ T ξ‖ ≤ C * fourierDecay b T * ‖ξ‖^3 := by
  have hC' : 0 ≤ C := le_trans (mul_nonneg (by norm_num) (cubicSource_nonneg ha τ)) hC
  refine h.fourier_barrier (G := comparison b a μ)
    (P := fun t ξ => C * fourierDecay b t * ‖ξ‖^3) hb hT ?_ ?_ ?_ ?_ ?_ ξ
  · exact fun η t _ => (comparison_derivative hμ.finite_energy hb a t η).continuousAt.continuousWithinAt
  · intro η
    unfold fourierDecay
    fun_prop
  · intro t ht η
    exact ⟨comparison_norm b ha.le μ ht.1 η,mul_nonneg (mul_nonneg hC'
      (fourierDecay_pos b t).le) (by positivity)⟩
  · simpa [fourierDecay] using h0
  intro t ht M hm η
  haveI := h.prob t ht.1.le
  have hf : HasDerivAt (fourierDecay b) (fourierDecay b t * (-(b.betaTwo/8))) t := by
    simpa only [fourierDecay,mul_one] using ((hasDerivAt_id' t).const_mul (-(b.betaTwo/8))).exp
  refine ⟨_,_,comparison_derivative hμ.finite_energy hb a t η,
    (hf.const_mul C).mul_const (‖η‖^3),?_⟩
  have hg := cubic_gain hb fourier_continuous
    (gaussianWave_continuous (quadratic_continuous hμ.finite_energy b a t))
    fourier_norm (comparison_norm b ha.le μ ht.1.le) (mul_nonneg hC' (fourierDecay_pos b t).le) hm η
  exact (add_le_add (mul_le_mul_of_nonneg_left hg hb.mass_pos.le)
    (cubic_error hμ hb ht.1.le ha η)).trans (cubic_barrier hb hC t η)

end FengWangKac.Boltzmann
