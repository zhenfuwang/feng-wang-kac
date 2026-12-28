import FengWangKac.BoltzmannAppendixHeight

/-! # Normalized Fréchet derivatives and the logarithmic Hessian -/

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

abbrev Covector := Velocity →L[ℝ] ℝ
abbrev Bilinear := Velocity →L[ℝ] Covector

def slope (f : Velocity → ℝ) (v : Velocity) : Covector := (f v)⁻¹ • fderiv ℝ f v

def bend (f : Velocity → ℝ) (v : Velocity) : Bilinear :=
  (f v)⁻¹ • fderiv ℝ (fderiv ℝ f) v

theorem Weight.diff (h : Weight f c C s A) : Differentiable ℝ f :=
  h.smooth.differentiable (by norm_num)

theorem Weight.log (h : Weight f c C s A) : ContDiff ℝ 2 (logDensity f) :=
  h.smooth.log fun v => (h.pos v).ne'

theorem Weight.score (h : Weight f c C s A) : slope f = fderiv ℝ (logDensity f) :=
  funext fun v => ((h.diff v).hasFDerivAt.log (h.pos v).ne').fderiv.symm

theorem Weight.slope_diff (h : Weight f c C s A) : Differentiable ℝ (slope f) := by
  rw [h.score]
  exact (h.log.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl

theorem Weight.bend_eq (h : Weight f c C s A) (v : Velocity) :
    bend f v = fderiv ℝ (slope f) v + (slope f v).smulRight (slope f v) := by
  have he : fderiv ℝ f = fun v => f v • slope f v := by
    rw [h.score]
    exact density_derivative h.pos (h.log.differentiable (by norm_num))
  have hd := ((h.diff v).hasFDerivAt.smul (h.slope_diff v).hasFDerivAt).fderiv
  change fderiv ℝ (fun v => f v • slope f v) v = _ at hd
  rw [bend,he,hd,congrFun he v]
  have hp := h.pos v
  ext ξ η
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smulRight_apply,smul_eq_mul]
  field_simp

theorem Weight.slope_deriv (h : Weight f c C s A) (v : Velocity) :
    fderiv ℝ (slope f) v = bend f v - (slope f v).smulRight (slope f v) :=
  eq_sub_of_add_eq (h.bend_eq v).symm

theorem Weight.bend_bound (h : Weight f c C s A) (v : Velocity) :
    ‖bend f v‖ ≤ ‖fderiv ℝ (fderiv ℝ (logDensity f)) v‖ + ‖slope f v‖ ^ 2 := by
  rw [h.bend_eq]
  rw [h.score,sq,← ContinuousLinearMap.norm_smulRight_apply]
  exact norm_add_le (fderiv ℝ (fderiv ℝ (logDensity f)) v)
    ((fderiv ℝ (logDensity f) v).smulRight (fderiv ℝ (logDensity f) v))

theorem Weight.score_bound (h : Weight f c C s A) (v : Velocity) :
    ‖fderiv ℝ (fderiv ℝ (logDensity f)) v‖ ≤ ‖bend f v‖ + ‖slope f v‖ ^ 2 := by
  rw [← h.score,h.slope_deriv]
  rw [sq,← ContinuousLinearMap.norm_smulRight_apply]
  exact norm_sub_le (bend f v) ((slope f v).smulRight (slope f v))

def SlopeCap (f : Velocity → ℝ) (C s K : ℝ) : Prop :=
  ∀ v, ‖slope f v‖^2 ≤ K * height C s f v

def BendCap (f : Velocity → ℝ) (C s K : ℝ) : Prop :=
  ∀ v, ‖bend f v‖ ≤ K * height C s f v

theorem Weight.initial (h : Weight f c C s A) (hf : Datum f C' a L) :
    SlopeCap f C s ((L+L^2)/s) ∧ BendCap f C s ((L+L^2)/s) := by
  have hl := hf.nonneg
  have hs := h.bounds.decay
  have he (v) : (L+L^2) * bracket v ^ 2 ≤ (L+L^2)/s * height C s f v := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.coercive v) (by positivity : 0 ≤ (L+L^2)/s))
    field_simp
    exact le_rfl
  have hg (v) : ‖slope f v‖ ^ 2 ≤ L^2 * bracket v ^ 2 := by
    rw [h.score,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hf.first v) _
  constructor
  · exact fun v => (hg v).trans <| le_trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hl) (sq_nonneg _)) (he v)
  exact fun v => (h.bend_bound v).trans <| (add_le_add (hf.second v) (hg v)).trans
    ((add_mul _ _ _).symm.le.trans (he v))

end Regularized
end Appendix

end FengWangKac.Boltzmann
