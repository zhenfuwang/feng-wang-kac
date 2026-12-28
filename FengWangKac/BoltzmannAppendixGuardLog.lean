import FengWangKac.BoltzmannAppendixFloor
import FengWangKac.BoltzmannAppendixInitialBudget

/-! # Polynomial derivative bounds obtained from the logarithmic derivatives -/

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

theorem cap_of_tail (hc : Continuous f) (hk : 0 ≤ K) (hf : ∀ v, ‖f v‖ ≤ K*tail 8 v) :
    Cap f K 1 := by
  refine ⟨hc,hk,zero_le_one,fun v => ?_⟩
  rw [shield,one_mul,min_eq_right (tail_one _ _),← Real.norm_eq_abs]
  exact hf v

theorem guard_of_norms (hc : ContDiff ℝ 2 f) (hk : 0 ≤ K)
    (h₀ : ∀ v, ‖f v‖ ≤ K*tail 8 v)
    (h₁ : ∀ v, ‖fderiv ℝ f v‖ ≤ K*tail 8 v)
    (h₂ : ∀ v, ‖fderiv ℝ (fderiv ℝ f) v‖ ≤ K*tail 8 v) : Guard 2 f K 1 1 := by
  have hd := hc.fderiv_right (m := 1) (by norm_num)
  refine ⟨cap_of_tail hc.continuous hk h₀,hc.differentiable (by norm_num),fun i => ?_⟩
  have hi : ContDiff ℝ 1 (D (basis i) f) := hd.clm_apply contDiff_const
  rw [mul_one]
  refine ⟨cap_of_tail hi.continuous hk (fun v => ?_),hi.differentiable le_rfl,fun j => ?_⟩
  · exact ((fderiv ℝ f v).le_opNorm _).trans (by rw [norm_basis,mul_one]; exact h₁ v)
  rw [mul_one]
  apply cap_of_tail (word_continuous (n := 2) (I := [j,i]) (by simpa using hc) (by simp)) hk
  intro v
  have he := ((hd.differentiable le_rfl v).hasFDerivAt.clm_apply
    (hasFDerivAt_const (basis i) v)).fderiv
  change ‖D (basis j) (D (basis i) f) v‖ ≤ _
  unfold D
  rw [he]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.zero_apply,map_zero,ContinuousLinearMap.flip_apply,zero_add]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [norm_basis,mul_one]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (by rw [norm_basis,mul_one]; exact h₂ v)

theorem guard_of_log {p₀ : Velocity → ℝ} (hp : ∀ v, 1 ≤ p₀ v)
    (hc : ContDiff ℝ 2 f) (hf : ∀ v, 0 < f v) (hl : 0 ≤ L) (hk : 0 ≤ K)
    (h₀ : ∀ v, p₀ v ^ 2 * f v ≤ K*tail 8 v)
    (h₁ : ∀ v, ‖fderiv ℝ (logDensity f) v‖ ≤ L * p₀ v)
    (h₂ : ∀ v, ‖fderiv ℝ (fderiv ℝ (logDensity f)) v‖ ≤ L * p₀ v ^ 2) :
    Guard 2 f ((1+L+L^2)*K) 1 1 := by
  have hd : ContDiff ℝ 2 (logDensity f) := hc.log fun v => (hf v).ne'
  have he := density_derivative hf (hd.differentiable (by norm_num))
  have h₃ (v) : ‖fderiv ℝ f v‖ ≤ L*p₀ v*f v := by
    rw [he,norm_smul,Real.norm_of_nonneg (hf v).le,mul_comm _ (f v)]
    exact mul_le_mul_of_nonneg_left (h₁ v) (hf v).le
  have hb (v) : (1+L+L^2)*(p₀ v^2*f v) ≤ (1+L+L^2)*K*tail 8 v := by
    rw [mul_assoc (1+L+L^2) K]
    exact mul_le_mul_of_nonneg_left (h₀ v) (by positivity)
  refine guard_of_norms hc (by positivity) (fun v => ?_) (fun v => ?_) (fun v => ?_)
  · rw [Real.norm_of_nonneg (hf v).le]
    exact ((le_mul_of_one_le_left (hf v).le (one_le_pow₀ (hp v) (n := 2))).trans
      (le_mul_of_one_le_left (mul_nonneg (sq_nonneg _) (hf v).le)
        (by linarith [sq_nonneg L]))).trans (hb v)
  · have hs : 0 ≤ p₀ v := zero_le_one.trans (hp v)
    refine (h₃ v).trans (le_trans ?_ (hb v))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith [sq_nonneg L])
      (by nlinarith [hp v]) hs (by positivity)) (hf v).le
  have hdd := (hd.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl
  rw [he]
  refine (Packets.derivative_smul (hc.differentiable (by norm_num) v) (hdd v)).trans ?_
  rw [abs_of_pos (hf v)]
  have hv := (hf v).le
  have hv' := zero_le_one.trans (hp v)
  refine (add_le_add (mul_le_mul_of_nonneg_left (h₂ v) hv)
    (mul_le_mul (h₃ v) (h₁ v) (norm_nonneg _) (by positivity))).trans (le_trans ?_ (hb v))
  linarith only [mul_nonneg (sq_nonneg (p₀ v)) hv]

end Regularized
end Appendix

end FengWangKac.Boltzmann
