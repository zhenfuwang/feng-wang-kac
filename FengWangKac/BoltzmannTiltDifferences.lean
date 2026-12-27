import FengWangKac.BoltzmannTiltBlurComparison

/-! # First and mixed second differences with relative constants -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R D K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H P Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}
open Sums Sharp.Rosenthal
variable {M d₀ B₁ θ : ℝ} {F G : Configuration n → ℝ}

namespace Tilt
open Uniformization
variable {W W' W₀ : Rate} {γ ν₀ L₀ L₁ L₂ R₀ C₀ A₀ T₀ : ℝ} {β : ℝ → ℝ}
variable {V : Configuration n} {S : Set (Configuration n)}
variable {p₀ : Pair} {σ ω : Direction} {x₀ : State n}
variable {p₁ p₂ : Pair} {v₀ v₁ v₂ w₀ w₁ w₂ : Velocity} {b₀ : Angular}
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ d₁ d₂ d₃ : ℝ}
open scoped InnerProductSpace NNReal
variable {φ ψ : ℝ → Configuration n → ℝ} {z₀ : State n} {Φ Ψ : Configuration n → ℝ}
variable {u₀ : ℝ → Velocity → ℝ} {a₄ a₅ c₄ c₅ L₃ L₄ C₁ C₂ : ℝ}

/-- The mixed estimate is required only on displacements of norm at most two. -/
structure Differences (P : Pair → ℝ) (M D : ℝ) : Prop where
  first_nonneg : 0 ≤ M
  mixed_nonneg : 0 ≤ D
  positive : ∀ p, 0 ≤ P p
  first : ∀ p u : Pair, ‖u‖ ≤ 2 → |P (p+u) - P p| ≤ M*‖u‖*P p
  mixed : ∀ p u v : Pair, ‖u‖ ≤ 2 → ‖v‖ ≤ 2 →
    |(P (p+v+u)-P (p+v)) - (P (p+u)-P p)| ≤ D*‖u‖*‖v‖*P p

def firstFactor (K : ℝ) := K*exp (2*K)

theorem firstFactor_nonneg (hk : 0 ≤ K) : 0 ≤ firstFactor K :=
  mul_nonneg hk (exp_pos _).le

theorem Spatial.translate (h : Spatial P K) (p u : Pair) :
    P (p+u) ≤ exp (K*‖u‖)*P p := by
  simpa only [add_sub_cancel_left] using h.compare (p+u) p

theorem Spatial.increment (h : Spatial P K) (p u : Pair) :
    P (p+u) - P p ≤ K*‖u‖*P (p+u) := by
  have he := h.translate p u
  rw [← div_le_iff₀' (exp_pos _),div_eq_mul_inv,
    ← exp_neg] at he
  linarith only [he,mul_le_mul_of_nonneg_left (add_one_le_exp (-(K*‖u‖))) (h.nonneg (p+u))]

theorem Spatial.first_difference (h : Spatial P K) (p u : Pair) (hu : ‖u‖ ≤ 2) :
    |P (p+u)-P p| ≤ firstFactor K*‖u‖*P p := by
  have hk := h.slope
  have hp := h.nonneg p
  have hh : 1 ≤ exp (2*K) := one_le_exp_iff.mpr (by positivity)
  unfold firstFactor
  refine abs_le.mpr ⟨?_,?_⟩
  · have hi := h.increment (p+u) (-u)
    rw [add_neg_cancel_right,norm_neg] at hi
    linarith only [hi,mul_le_mul_of_nonneg_right hh
      (by positivity : 0 ≤ K*‖u‖*P p)]
  have he := (h.translate p u).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hu hk] : K*‖u‖ ≤ 2*K)) hp)
  linarith only [h.increment p u,mul_le_mul_of_nonneg_left he (mul_nonneg hk (norm_nonneg u))]

theorem Differences.scale (h : Differences P M D) (hc : 0 ≤ C) :
    Differences (fun p => C*P p) M D := by
  refine ⟨h.first_nonneg,h.mixed_nonneg,fun _ => mul_nonneg hc (h.positive _),
    fun p u hu => ?_,fun p u v hu hv => ?_⟩
  · rw [← mul_sub,abs_mul,abs_of_nonneg hc,mul_left_comm (M*‖u‖)]
    exact mul_le_mul_of_nonneg_left (h.first p u hu) hc
  rw [← mul_sub,← mul_sub,← mul_sub,abs_mul,abs_of_nonneg hc,mul_left_comm (D*‖u‖*‖v‖)]
  exact mul_le_mul_of_nonneg_left (h.mixed p u v hu hv) hc

end Tilt

end Matching

end FengWangKac.Boltzmann
