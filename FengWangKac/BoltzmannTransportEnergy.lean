import FengWangKac.BoltzmannTransportQuadratic

/-! # Centered second moments and recovery of linear momentum -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Transport
open MeasureTheory
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type} {Ω : Type} [MeasurableSpace Ω]
variable {K L M T R C D ε η δ r s t u : ℝ} {y z v w : E}


open Continuation Continuation.Viscosity Continuation.Viscosity.Comparison
open Fisher KacFisherPropagation ParticleFI ParticleFI.Marginal Sums
open Appendix Appendix.ClassicalUpgrade

variable {k n : ℕ} {γ I J a c Λ l ν₀ : ℝ} {b : Angular} {β : ℝ → ℝ}
variable {f g h ψ : Velocity → ℝ} {p : Pair}
variable {U : ∀ k, ℝ → Configuration k → ℝ}
variable {Z : ∀ n, ℝ → State n} {φ : ℕ → ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {S : Scheme b γ f} {B : Mixture b γ f I U}

variable {a₀ : Control} {p₀ : Observable}
variable {P : Fin k → Observable} {c₀ : Fin k → ℝ}

variable {A₁ : ∀ k, Configuration k → ℝ}
variable {μ₁ : DeFinetti A₁ I}

variable {a₁ : ℝ → Control} {P₁ : ℕ → Observable}
variable {a₂ : ℕ → ℝ → Control} {W₀ : Dynamics b γ}

variable {μ : Measure Ω} {A₂ : ℕ → Ω → ℝ}
open TopologicalSpace Metric

variable {A : ℕ → Control}
variable {a₃ : ℝ → Control}

variable {a₄ : ℝ → Velocity → ℝ} {J₀ : ℝ → ℝ}

variable {H₀ : Realization b γ f P₁ T u K L a₂ a₄ J₀} {W : Dynamics b γ}

variable {σ : ℕ → ℕ} {p₁ : Observable}
variable {g₁ g₂ : ℝ → Velocity → ℝ} {v₀ w₀ x₀ : Velocity}
variable {R₀ I₀ M₀ L₀ D₀ K₀ c₁ A₀ Q r₀ s₀ : ℝ}
open Fisher.Temporal JointEntropyPair Sharp LongTime
variable {H₁ F G A B₁ ρ d αθ ζ c₀ : ℝ} {e₀ : Event} {e : Direction}
variable {v₁ v₂ w₁ w₂ x₁ y₁ : Velocity}


theorem Slice.energy_integrable (h : Slice f M) : Integrable (fun v => ‖v‖^2*f v) := by
  have hm := h.density.measurable
  refine h.fourth.integrable.mono' (by fun_prop) (ae_of_all _ fun v => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (h.density.nonneg _))]
  apply mul_le_mul_of_nonneg_right _ (h.density.nonneg _)
  rw [show 2+(2:ℝ) = ↑(2+2:ℕ) by norm_num,rpow_natCast,pow_add,bracket_sq]
  nlinarith [sq_nonneg (‖v‖^2),sq_nonneg ‖v‖]

theorem centered_integrable (hf : Density f) (hi : Integrable (fun v => ‖v‖^2*f v))
    (x : Velocity) : Integrable (fun v => ‖v-x‖^2*f v) := by
  have hm := hf.measurable
  refine ((hi.add (hf.integrable.const_mul (‖x‖^2))).const_mul 2).mono'
    (by fun_prop) (ae_of_all _ fun v => ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hf.nonneg _)),← add_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hf.nonneg _)
  nlinarith [sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr (norm_sub_le v x),
    sq_nonneg (‖v‖-‖x‖)]

theorem centered_scalar (hf : Density f) (hi : Integrable (fun v => ‖v‖^2*f v))
    (x : Velocity) : Tendsto (fun n => scalar (energyTest x n).ψ f) atTop
      (𝓝 (∫ v, ‖v-x‖^2*f v)) := by
  refine tendsto_integral_of_dominated_convergence _
    (fun n => ((energyTest x n).int hf).aestronglyMeasurable)
    (centered_integrable hf hi x) (fun n => ae_of_all _ fun v => ?_)
    (ae_of_all _ fun v => (energyTest_limit x v).mul_const _)
  rw [Real.norm_of_nonneg (mul_nonneg ((energyTest x n).regular.range v).1 (hf.nonneg _))]
  exact mul_le_mul_of_nonneg_right (energyTest_le x v n) (hf.nonneg v)

theorem centered_momentum (hf : Density f) (hi : Integrable (fun v => ‖v‖^2*f v))
    (x : Velocity) : (∫ v, ⟪v,x⟫_ℝ*f v) =
      ((∫ v, ‖v‖^2*f v)+‖x‖^2-(∫ v, ‖v-x‖^2*f v))/2 := by
  have he : (fun v => ⟪v,x⟫_ℝ*f v) =
      fun v => (‖v‖^2*f v+‖x‖^2*f v-‖v-x‖^2*f v)/2 := by
    ext v
    rw [norm_sub_sq_real]
    ring
  have hj : Integrable (fun v => ‖v‖^2*f v+‖x‖^2*f v) := hi.add (hf.integrable.const_mul _)
  rw [he,integral_div,integral_sub hj
    (centered_integrable hf hi x),integral_add hi (hf.integrable.const_mul _),
    integral_const_mul,hf.mass,mul_one]

end Transport
end FengWangKac.Boltzmann
