import FengWangKac.BoltzmannAppendixGuardProfile

/-! # Uniform logarithmic derivative bounds for the pure polynomial tail -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}

theorem plain_first (v : Velocity) :
    ‖fderiv ℝ (logDensity (tailDensity 0)) v‖ ≤ 26 := by
  have he := linearEnergy_pos v
  rw [tail_score le_rfl,norm_smul,Real.norm_eq_abs,innerSL_apply_norm,slope,
    abs_neg,mul_zero,zero_add,abs_of_pos (by positivity : 0 < 8*(linearEnergy v)⁻¹)]
  have hh : (linearEnergy v)⁻¹ * ‖v‖ ≤ 1 := by
    rw [inv_mul_le_iff₀ he,mul_one,linearEnergy]
    nlinarith [sq_nonneg (‖v‖-1)]
  linarith only [hh]

theorem plain_second (v : Velocity) :
    ‖fderiv ℝ (fderiv ℝ (logDensity (tailDensity 0))) v‖ ≤ 26 := by
  rw [tail_score le_rfl]
  refine (Packets.derivative_smul (slope_derivative 0 v).differentiableAt
    (innerSL ℝ : Velocity →L[ℝ] Velocity →L[ℝ] ℝ).differentiableAt).trans ?_
  have he := linearEnergy_pos v
  rw [ContinuousLinearMap.fderiv,(slope_derivative 0 v).fderiv,norm_smul,innerSL_apply_norm,
    Real.norm_of_nonneg (by positivity : 0 ≤ 16*(linearEnergy v ^ 2)⁻¹)]
  have h₁ := (mul_le_of_le_one_right (abs_nonneg _) inner_norm).trans
    (slope_bound (left_mem_Icc.mpr zero_le_one) v)
  have h₂ : (linearEnergy v ^ 2)⁻¹ * ‖v‖^2 ≤ 1 := by
    rw [inv_mul_le_iff₀ (sq_pos_of_pos he),mul_one,linearEnergy]
    nlinarith [sq_nonneg (‖v‖^2)]
  linarith only [h₁,h₂]

theorem guard_plain : ∃ K, Guard 2 (tailDensity 0) K 1 1 := by
  have hp := tailScale_pos (le_refl (0:ℝ))
  refine ⟨_,guard_of_log (p₀ := fun _ => 1) (fun _ => le_rfl)
    (contDiff_const.mul (tailExponent_smooth 0).exp) (tail_density le_rfl).pos
    (L := 26) (by norm_num) hp.le (fun v => ?_) (fun v => ?_) (fun v => ?_)⟩
  · simp [tailDensity,tail_formula]
  · simpa using plain_first v
  · simpa using plain_second v

theorem guard_tail (s : ℝ) : ∃ K, Guard 2 (profile s (tailDensity s)) K 1 1 := by
  obtain ⟨K,hk⟩ := guard_plain
  have he : profile s (tailDensity s) = fun v => (tailScale s / tailScale 0) * tailDensity 0 v := by
    have hp := tailScale_pos (le_refl (0:ℝ))
    funext v
    rw [profile_tail,tailDensity,tail_formula]
    simp only [neg_zero,zero_mul,exp_zero,one_mul]
    field_simp
  rw [he]
  exact ⟨_,hk.scale _⟩

end Regularized
end Appendix

end FengWangKac.Boltzmann
