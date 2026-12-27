import FengWangKac.BoltzmannTiltConvolution

/-! # The mollified likelihood keeps the same spatial comparison -/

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

namespace Spatial

variable (h : Spatial P K)
include h

theorem blur_symm (δ : ℝ) (p : Pair) : blur P δ p.swap = blur P δ p := by
  let e : Pair ≃ᵐ Pair := MeasurableEquiv.prodComm _ _
  have he : MeasurePreserving e volume volume :=
    Measure.measurePreserving_swap (μ := (volume : Measure Velocity)) (ν := volume)
  unfold blur
  rw [← he.integral_comp' (fun q => kernelPair q * P (p.swap + δ • q))]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  change product SmoothProfile.kernel SmoothProfile.kernel q.swap * P (p + δ • q).swap = _
  rw [product_swap,h.symm]
  rfl

theorem blur_test (δ : ℝ) : Test (blur P δ) := by
  obtain ⟨B,hB⟩ := h.test.bound
  refine ⟨blur_meas h.test δ,B,fun p => ?_⟩
  exact abs_le.mpr ⟨blur_lower h.test (fun _ _ => (abs_le.mp (hB _)).1),
    blur_upper h.test (fun _ _ => (abs_le.mp (hB _)).2)⟩

theorem blur_spatial (δ : ℝ) : Spatial (blur P δ) K := by
  refine ⟨h.slope,h.blur_test δ,fun _ => blur_lower h.test (fun _ _ => h.nonneg _),
    h.blur_symm δ,fun p q => ?_⟩
  unfold blur
  rw [← integral_const_mul]
  refine integral_mono (blur_integrable h.test δ p)
    ((blur_integrable h.test δ q).const_mul _) (fun u => ?_)
  have hh := h.compare (p+δ • u) (q+δ • u)
  rw [add_sub_add_right_eq_sub] at hh
  rw [mul_left_comm (exp _)]
  exact mul_le_mul_of_nonneg_left hh (kernelPair_pos _)

theorem blur_close (hd : 0 ≤ δ) (p : Pair) :
    exp (-(K*δ))*P p ≤ blur P δ p ∧ blur P δ p ≤ exp (K*δ)*P p := by
  have hi (q : Pair) (hq : ‖q‖ ≤ 1) : ‖p+δ • q-p‖ ≤ δ := by
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hd]
    exact mul_le_of_le_one_right hd hq
  constructor
  · refine blur_lower h.test (fun q hq => ?_)
    rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)]
    refine (h.compare _ _).trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ h.slope)) (h.nonneg _))
    rw [norm_sub_rev]
    exact hi q hq
  refine blur_upper h.test (fun q hq => ?_)
  exact (h.compare _ _).trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (hi q hq) h.slope)) (h.nonneg _))

end Spatial

end Tilt

end Matching

end FengWangKac.Boltzmann
