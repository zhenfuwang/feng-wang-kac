import FengWangKac.BoltzmannHSLwhApprox

/-! # Convexity of the shifted particle Fisher functional -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

open MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ} {i j : Fin n} {V W : Configuration n} {p : Pair} {σ e d : Direction}
variable {F G H : Configuration n → ℝ} {x y z : State n} {C : Set (State n)}
variable {b : Angular} {γ ε δ Λ c h s t a r M K L : ℝ}

variable {τ u ν₀ l D : ℝ} {β : ℝ → ℝ}
variable {f g q : C(Direction, ℝ)} {R : Orthogonal}

variable {P : ℝ → SphereOperator} {ξ η v w u₀ : Velocity}
variable {A : Velocity →L[ℝ] Velocity} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {α β₀ : ℝ} {π₀ : Equiv.Perm (Fin n)}

theorem Core.mix (hf : Core F) (hg : Core G) (hα : 0 ≤ α) (hβ : 0 ≤ β₀) :
    Core (α • F + β₀ • G) :=
  ⟨(contDiff_const.smul hf.regular).add (contDiff_const.smul hg.regular),
    (hf.compact.smul_left).add hg.compact.smul_left,
    fun V => add_nonneg (mul_nonneg hα (hf.pos V)) (mul_nonneg hβ (hg.pos V))⟩

theorem Core.mix_state (hf : Core F) (hg : Core G) (hα : 0 ≤ α) (hβ : 0 ≤ β₀) :
    (hf.mix hg hα hβ).state = α • hf.state + β₀ • hg.state := by
  apply Lp.ext
  filter_upwards [(hf.mix hg hα hβ).ae,hf.ae,hg.ae,Lp.coeFn_add (α • hf.state) (β₀ • hg.state),
    Lp.coeFn_smul α hf.state,Lp.coeFn_smul β₀ hg.state] with V h₁ h₂ h₃ h₄ h₅ h₆
  simp only [h₁,h₄,Pi.add_apply,h₅,h₆,Pi.smul_apply,h₂,h₃]

theorem Core.gradient_mix (hf : Core F) (hg : Core G) (hα : 0 ≤ α) (hβ : 0 ≤ β₀)
    (i : Fin n) (V : Configuration n) :
    particleGradient (α • F + β₀ • G) i V =
      α • particleGradient F i V + β₀ • particleGradient G i V := by
  rw [particleGradient_eq ((hf.mix hg hα hβ).derivative V),
    particleGradient_eq (hf.derivative V),particleGradient_eq (hg.derivative V),
    fderiv_add ((hf.derivative V).const_smul α) ((hg.derivative V).const_smul β₀),
    fderiv_const_smul (hf.derivative V),fderiv_const_smul (hg.derivative V),
    ContinuousLinearMap.add_comp,ContinuousLinearMap.smul_comp,ContinuousLinearMap.smul_comp,
    map_add,map_smulₛₗ,map_smulₛₗ]
  rfl

private theorem scalar_mix {x y f g : ℝ} (hf : 0 < f) (hg : 0 < g)
    (hα : 0 ≤ α) (hβ : 0 ≤ β₀) (hp : 0 < α*f + β₀*g) :
    (α*x + β₀*y)^2 / (α*f + β₀*g) ≤ α*(x^2/f) + β₀*(y^2/g) := by
  field_simp
  linarith only [mul_nonneg (mul_nonneg hα hβ) (sq_nonneg (g*x-f*y))]

theorem Core.density_mix (hf : Core F) (hg : Core G) (hα : 0 ≤ α) (hβ : 0 ≤ β₀)
    (he : α+β₀ = 1) (ha : 0 < a) (V : Configuration n) :
    density a (α • F + β₀ • G) V ≤ α * density a F V + β₀ * density a G V := by
  have h₁ : a + (α • F + β₀ • G) V = α * (a + F V) + β₀ * (a + G V) := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linarith only [congrArg (· * a) he]
  have hp := (add_pos_of_pos_of_nonneg ha ((hf.mix hg hα hβ).pos V)).trans_eq h₁
  simp only [density,blockSum,h₁,hf.gradient_mix hg hα hβ,norm_coordinates,PiLp.add_apply,
    PiLp.smul_apply,smul_eq_mul,Finset.sum_div,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
    scalar_mix (add_pos_of_pos_of_nonneg ha (hf.pos V)) (add_pos_of_pos_of_nonneg ha (hg.pos V))
      hα hβ hp

theorem Core.information_mix (hf : Core F) (hg : Core G) (hα : 0 ≤ α) (hβ : 0 ≤ β₀)
    (he : α+β₀ = 1) (ha : 0 < a) :
    information a (α • F + β₀ • G) ≤ α * information a F + β₀ * information a G := by
  have hi := (hf.integrable ha).const_mul α
  have hj := (hg.integrable ha).const_mul β₀
  rw [information,information,information,← integral_const_mul,← integral_const_mul,
    ← integral_add hi hj]
  exact integral_mono ((hf.mix hg hα hβ).integrable ha) (hi.add hj)
    (hf.density_mix hg hα hβ he ha)

end ParticleFI
end FengWangKac.Boltzmann
