import FengWangKac.BoltzmannTiltMixedKernel
import FengWangKac.BoltzmannTiltRounded

/-! # One inverse smoothing scale for the mixed second difference -/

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

theorem Spatial.blur_mixed (h : Spatial P K) (hc : TestBound kernelPair C)
    (hd : δ ∈ Ioc (0:ℝ) 1) (p u v : Pair) (hu : ‖u‖ ≤ 2) (hv : ‖v‖ ≤ 2) :
    |(blur P δ (p+v+u)-blur P δ (p+v)) - (blur P δ (p+u)-blur P δ p)| ≤
      mixedFactor K C*δ⁻¹*‖u‖*‖v‖*blur P δ p := by
  let w := offsetVector δ v
  have hi : Integrable (fun q : Pair => unitCap (q+w)) :=
    (translate_preserving w).integrable_comp_of_integrable cap_integrable
  have hj := ((hi.add'' cap_integrable).const_mul (C*‖w‖)).mul_const
    (firstFactor K*‖u‖*(exp (3*K)*P p))
  rw [blur_mixed_eq hd.1 h.test,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hj
    (ae_of_all _ fun q => mixed_kernel_bound h hc hd p u v q hu hv)).trans ?_
  rw [integral_mul_const,integral_const_mul,integral_add hi cap_integrable,
    Sums.pull_integral (translate_preserving w) cap_integrable]
  have hk := h.slope
  have hf := firstFactor_nonneg hk
  have hp := capMass_nonneg
  have hC := hc.nonneg
  have hδ := hd.1
  have hb := (h.blur_spatial δ).nonneg p
  have hs := (h.blur_close hd.1.le p).1
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)] at hs
  have hh : P p ≤ exp K * blur P δ p :=
    hs.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (mul_le_of_le_one_right hk hd.2)) hb)
  have he := mul_le_mul_of_nonneg_left hh (by positivity :
    0 ≤ 2*capMass*C*δ⁻¹*‖v‖*firstFactor K*‖u‖*exp (3*K))
  rw [mixedFactor,show 4*K = 3*K+K by ring,exp_add]
  have hw : ‖w‖ = δ⁻¹*‖v‖ := offset_size hδ _
  rw [hw]
  change C * (δ⁻¹*‖v‖) * (capMass+capMass) * _ ≤ _
  linarith only [he]

theorem Spatial.blur_differences (h : Spatial P K) (hc : TestBound kernelPair C)
    (hd : δ ∈ Ioc (0:ℝ) 1) :
    Differences (blur P δ) (firstFactor K) (mixedFactor K C*δ⁻¹) := by
  have hj := h.blur_spatial δ
  exact ⟨firstFactor_nonneg h.slope,mul_nonneg (mixedFactor_nonneg h.slope hc.nonneg)
    (inv_nonneg.mpr hd.1.le),hj.nonneg,hj.first_difference,h.blur_mixed hc hd⟩

theorem round_differences (hf : PositiveDensity f) (h : Spatial P K)
    (hp : ∀ p, 1/2 ≤ P p) (hc : TestBound kernelPair C) (hd : δ ∈ Ioc (0:ℝ) 1) :
    Differences (roundPair f P δ) (firstFactor K) (mixedFactor K C*δ⁻¹) :=
  (h.blur_differences hc hd).scale (inv_nonneg.mpr ((by norm_num : (0:ℝ) ≤ 1/2).trans
    (normalizer_lower hf (h.blur_test δ) (fun _ => blur_lower h.test (fun _ _ => hp _)))))

end Tilt

end Matching

end FengWangKac.Boltzmann
