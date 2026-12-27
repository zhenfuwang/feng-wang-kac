import FengWangKac.BoltzmannTiltDifferences

/-! # Moving one finite difference onto the smoothing kernel -/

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

def offsetVector (δ : ℝ) (v : Pair) := -(δ⁻¹ • v)

theorem offset_cancel (hd : 0 < δ) (v : Pair) : δ • offsetVector δ v = -v := by
  rw [offsetVector,smul_neg,smul_inv_smul₀ hd.ne']

theorem offset_size (hd : 0 < δ) (v : Pair) : ‖offsetVector δ v‖ = δ⁻¹*‖v‖ := by
  rw [offsetVector,norm_neg,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hd.le)]

theorem translate_preserving (w : Pair) :
    MeasurePreserving (fun q => q+w) volume volume := by
  rw [Measure.volume_eq_prod]
  exact (measurePreserving_add_right volume w.1).prod (measurePreserving_add_right volume w.2)

def offsetAverage (P : Pair → ℝ) (δ : ℝ) (p w q : Pair) :=
  kernelPair (q+w) * P (p+δ • q)

theorem offsetAverage_int (ht : Test P) (δ : ℝ) (p w : Pair) :
    Integrable (offsetAverage P δ p w) := by
  have hi : Integrable (fun q : Pair => kernelPair (q+w)) :=
    (translate_preserving w).integrable_comp_of_integrable kernelPair_int
  exact weighted_test hi (ht.comp (by fun_prop))

theorem blur_translate (hd : 0 < δ) (ht : Test P) (p v : Pair) :
    blur P δ (p+v) = ∫ q, offsetAverage P δ p (offsetVector δ v) q := by
  rw [blur,← Sums.pull_integral (translate_preserving (offsetVector δ v))
    (blur_integrable ht δ (p+v))]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  dsimp only
  rw [offsetAverage,smul_add,offset_cancel hd]
  congr 2
  abel

theorem blur_mixed_eq (hd : 0 < δ) (ht : Test P) (p u v : Pair) :
    let w := offsetVector δ v
    (blur P δ (p+v+u) - blur P δ (p+v)) - (blur P δ (p+u) - blur P δ p) =
      ∫ q, (kernelPair (q+w)-kernelPair q) * (P (p+δ • q+u) - P (p+δ • q)) := by
  intro w
  rw [add_right_comm p v u,blur_translate hd ht (p+u) v,blur_translate hd ht p v]
  unfold blur
  have hi := offsetAverage_int ht δ (p+u) w
  have hj := offsetAverage_int ht δ p w
  have hk := blur_integrable ht δ (p+u)
  have hl := blur_integrable ht δ p
  rw [← integral_sub hi hj,← integral_sub hk hl,← integral_sub (hi.sub' hj) (hk.sub' hl)]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  dsimp only [offsetAverage]
  rw [add_right_comm p u]
  ring

theorem kernel_change (hc : TestBound kernelPair C) (q w : Pair) :
    |kernelPair (q+w)-kernelPair q| ≤ C*‖w‖*(unitCap (q+w) + unitCap q) := by
  by_cases h : kernelPair (q+w)-kernelPair q = 0
  · rw [h,abs_zero]
    exact mul_nonneg (mul_nonneg hc.nonneg (norm_nonneg _))
      (add_nonneg (cap_nonneg _) (cap_nonneg _))
  have he := hc.first_difference (q+w) q
  rw [Real.norm_eq_abs,add_sub_cancel_left] at he
  exact he.trans (le_mul_of_one_le_right (abs_nonneg _ |>.trans he) (kernel_cap_pair _ _ h))

end Tilt

end Matching

end FengWangKac.Boltzmann
