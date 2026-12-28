import FengWangKac.BoltzmannAppendixInitialBudget
import FengWangKac.BoltzmannAppendixTilt

/-! # The approximating tail at an arbitrary fixed Gaussian exponent -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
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
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ} {P : Velocity →L[ℝ] ℝ}

/-- The cost may depend on the chosen exponent, but is independent of the
amount of tail added to the original density. -/
theorem fixed_tail_datum (hs : 0 < s) : Datum (tailDensity s) (tailScale s) s (26+2*s) := by
  have hp := tailScale_pos hs.le
  have he : fderiv ℝ (logDensity (tailDensity s)) = fun v =>
      fderiv ℝ (logDensity (tailDensity 0)) v - (2*s) • innerSL ℝ v := by
    rw [tail_score hs.le,tail_score le_rfl]
    funext v
    rw [← sub_smul,show slope 0 v - 2*s = slope s v by unfold slope; ring]
  refine ⟨tail_density hs.le,contDiff_const.mul (tailExponent_smooth s).exp,hp,hs,
    by positivity,fun v => ?_,fun v => ?_,fun v => ?_⟩
  · rw [tailDensity,tail_formula]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (exp_pos _).le (Decay.tail_one _ _)) hp.le
  · rw [he]
    refine (norm_sub_le _ _).trans ?_
    rw [tail_score le_rfl,norm_smul,norm_smul,Real.norm_eq_abs,innerSL_apply_norm,
      Real.norm_of_nonneg (by positivity : 0 ≤ 2*s),← add_mul]
    exact mul_le_mul (by linarith only [slope_bound (show (0:ℝ) ∈ Icc (0:ℝ) 1 from
      ⟨le_rfl,zero_le_one⟩) v]) (norm_le_bracket v) (norm_nonneg _) (by positivity)
  let P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ := (2*s) • innerSL ℝ
  have hP : ‖P‖ ≤ 2*s := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro z
    rw [show P z = (2*s) • innerSL ℝ z by rfl,norm_smul,innerSL_apply_norm,
      Real.norm_of_nonneg (by positivity : 0 ≤ 2*s)]
  have hd : DifferentiableAt ℝ (fderiv ℝ (logDensity (tailDensity 0))) v := by
    rw [tail_score le_rfl]
    exact (slope_derivative 0 v).differentiableAt.smul
      (innerSL ℝ : Velocity →L[ℝ] Velocity →L[ℝ] ℝ).differentiableAt
  rw [he]
  change ‖fderiv ℝ (fun y => fderiv ℝ (logDensity (tailDensity 0)) y - P y) v‖ ≤ _
  rw [fderiv_fun_sub hd P.differentiableAt,P.fderiv,add_mul]
  apply le_trans (norm_sub_le (fderiv ℝ (fderiv ℝ (logDensity (tailDensity 0))) v) P)
  apply add_le_add
  · exact tail_hessian (a := 0) ⟨le_rfl,zero_le_one⟩ v
  refine hP.trans (le_mul_of_one_le_right (by positivity) ?_)
  rw [bracket_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem fixed_initial_datum (hf : Datum f C a L) (hs : 0 < s) (ha : s ≤ a) :
    ∃ K M, ∀ δ ∈ Icc (0:ℝ) 1, Datum (approximation f s δ) K s M := by
  have he := fun δ (hd : δ ∈ Icc (0:ℝ) 1) => hf.mix (fixed_tail_datum hs) hd
  simp_rw [min_eq_right ha] at he
  exact ⟨_,_,he⟩

theorem fixed_initial_limit (s r : ℝ) (f : Velocity → ℝ) (v : Velocity) :
    Tendsto (fun n => approximation f s (stepSize r n) v) atTop (𝓝 (f v)) := by
  simpa [approximation,mix] using
    (((tendsto_const_nhds (x := (1:ℝ))).sub (stepSize_limit r)).mul_const (f v)).add
      ((stepSize_limit r).mul_const (tailDensity s v))

end Appendix

end FengWangKac.Boltzmann
