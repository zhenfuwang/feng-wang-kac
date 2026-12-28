import FengWangKac.BoltzmannAppendixDatum
import FengWangKac.BoltzmannPacketLogDerivative

/-! # Relative derivative bounds under addition and nonnegative scaling -/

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

structure Relative (f : Velocity → ℝ) (L M : ℝ) : Prop where
  smooth : ContDiff ℝ 2 f
  nonneg : ∀ v, 0 ≤ f v
  first : ∀ v, ‖fderiv ℝ f v‖ ≤ L * bracket v * f v
  second : ∀ v, ‖fderiv ℝ (fderiv ℝ f) v‖ ≤ M * bracket v^2 * f v

theorem Relative.diff (h : Relative f L M) : Differentiable ℝ f :=
  h.smooth.differentiable (by norm_num)

theorem Relative.diff' (h : Relative f L M) : Differentiable ℝ (fderiv ℝ f) :=
  (h.smooth.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl

theorem Relative.mono (h : Relative f L M) (hl : L ≤ L') (hm : M ≤ B') : Relative f L' B' :=
  ⟨h.smooth,h.nonneg,fun v => (h.first v).trans <| mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hl (bracket_pos v).le) (h.nonneg v),
    fun v => (h.second v).trans <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hm (sq_nonneg _)) (h.nonneg v)⟩

theorem Relative.add (hf : Relative f L M) (hg : Relative g L M) :
    Relative (fun v => f v + g v) L M := by
  have he : fderiv ℝ (fun v => f v + g v) = fun v => fderiv ℝ f v + fderiv ℝ g v :=
    funext fun v => fderiv_fun_add (hf.diff v) (hg.diff v)
  refine ⟨hf.smooth.add hg.smooth,fun v => add_nonneg (hf.nonneg v) (hg.nonneg v),
    fun v => ?_,fun v => ?_⟩
  · rw [he,mul_add]
    exact (norm_add_le _ _).trans (add_le_add (hf.first v) (hg.first v))
  rw [he,fderiv_fun_add (hf.diff' v) (hg.diff' v),mul_add]
  have hs := add_le_add (hf.second v) (hg.second v)
  exact (norm_add_le (fderiv ℝ (fderiv ℝ f) v) (fderiv ℝ (fderiv ℝ g) v)).trans hs

theorem Relative.scale (hf : Relative f L M) (hd : 0 ≤ d) :
    Relative (fun v => d*f v) L M := by
  have he : fderiv ℝ (fun v => d*f v) = fun v => d • fderiv ℝ f v :=
    funext fun v => fderiv_fun_const_smul (hf.diff v) d
  refine ⟨contDiff_const.mul hf.smooth,fun v => mul_nonneg hd (hf.nonneg v),
    fun v => ?_,fun v => ?_⟩
  · rw [he,norm_smul,Real.norm_of_nonneg hd,mul_left_comm (L * bracket v)]
    exact mul_le_mul_of_nonneg_left (hf.first v) hd
  rw [he,fderiv_fun_const_smul (hf.diff' v),
    mul_left_comm (M * bracket v^2)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hf.second v) hd)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_of_nonneg hd,mul_assoc]
  exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hd

theorem density_derivative (hp : ∀ v, 0 < f v) (hd : Differentiable ℝ (logDensity f)) :
    fderiv ℝ f = fun v => f v • fderiv ℝ (logDensity f) v := by
  have he : (fun v => exp (logDensity f v)) = f := funext fun v => Real.exp_log (hp v)
  funext v
  have h := (hd v).hasFDerivAt.exp.fderiv
  rw [he,show exp (logDensity f v) = f v from Real.exp_log (hp v)] at h
  exact h

theorem Datum.relative (hf : Datum f C a L) : Relative f L (L+L^2) := by
  have hd := hf.density.pos
  have he := density_derivative hd hf.control.diff
  have h₁ (v : Velocity) : ‖fderiv ℝ f v‖ ≤ L * bracket v * f v := by
    rw [he,norm_smul,Real.norm_of_nonneg (hd v).le,mul_comm _ (f v)]
    exact mul_le_mul_of_nonneg_left (hf.first v) (hd v).le
  refine ⟨hf.smooth,fun v => (hd v).le,h₁,fun v => ?_⟩
  have hdd := (hf.logarithm.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl
  rw [he]
  refine (Packets.derivative_smul (hf.smooth.differentiable (by norm_num) v) (hdd v)).trans ?_
  rw [abs_of_pos (hd v)]
  have hl := hf.nonneg
  have hb := (bracket_pos v).le
  have hp := (hd v).le
  exact (add_le_add (mul_le_mul_of_nonneg_left (hf.second v) hp)
    (mul_le_mul (h₁ v) (hf.first v) (norm_nonneg _) (by positivity))).trans_eq (by ring)

end Appendix

end FengWangKac.Boltzmann
