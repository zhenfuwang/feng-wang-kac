import FengWangKac.BoltzmannTransportPrice

/-! # Bounded smooth approximations of centered kinetic energy -/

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


def soften (δ a : ℝ) := a / (1+δ*a)

theorem soften_sub (hd : 0 < δ) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    soften δ a - soften δ c = (a-c) / ((1+δ*a)*(1+δ*c)) := by
  unfold soften
  field_simp
  ring

theorem square_distance (v w x : Velocity) :
    |‖v-x‖^2 - ‖w-x‖^2| ≤ (‖v-x‖+‖w-x‖)*‖v-w‖ := by
  have hi := abs_norm_sub_norm_le (v-x) (w-x)
  rw [sub_sub_sub_cancel_right] at hi
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (show 0 ≤ ‖v-x‖+‖w-x‖ by positivity)]
  exact mul_le_mul_of_nonneg_left hi (by positivity)

theorem soften_lipschitz (hd : 0 < δ) (v w x : Velocity) :
    |soften δ (‖v-x‖^2) - soften δ (‖w-x‖^2)| ≤ (2+δ⁻¹)*‖v-w‖ := by
  have hb : 0 < (1+δ*‖v-x‖^2)*(1+δ*‖w-x‖^2) := by positivity
  rw [soften_sub hd (sq_nonneg _) (sq_nonneg _),abs_div,abs_of_pos hb,div_le_iff₀ hb,
    mul_right_comm (2+δ⁻¹)]
  refine (square_distance v w x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have hle : 1+δ*(‖v-x‖^2+‖w-x‖^2) ≤ (1+δ*‖v-x‖^2)*(1+δ*‖w-x‖^2) := by
    nlinarith [show 0 ≤ δ^2*‖v-x‖^2*‖w-x‖^2 by positivity]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hle (by positivity))
  rw [add_mul, mul_add δ⁻¹,inv_mul_cancel_left₀ hd.ne']
  nlinarith [sq_nonneg (‖v-x‖-1),sq_nonneg (‖w-x‖-1),
    show 0 ≤ δ*(‖v-x‖^2+‖w-x‖^2) by positivity, inv_pos.mpr hd]

def energyTest (x : Velocity) (n : ℕ) : Observable := by
  have hd := (fraction_range n).1
  let ψ := fun v : Velocity => soften (fraction n) (‖v-x‖^2)
  have hr : ContDiff ℝ 2 ψ := by
    unfold ψ soften
    have hp : ContDiff ℝ 2 (fun v : Velocity => ‖v-x‖^2) :=
      (contDiff_id.sub contDiff_const).norm_sq (𝕜 := ℝ)
    exact hp.div (contDiff_const.add (contDiff_const.mul hp)) (fun v => by dsimp; positivity)
  refine ⟨ψ, 2+(fraction n)⁻¹, (fraction n)⁻¹,
    ⟨⟨hr.continuous.measurable,by positivity,fun v w => soften_lipschitz hd v w x⟩,hr,?_⟩⟩
  intro v
  unfold ψ soften
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ (by positivity),mul_add,inv_mul_cancel_left₀ hd.ne']
  exact le_add_of_nonneg_left (by positivity)

theorem energyTest_limit (x v : Velocity) :
    Tendsto (fun n => (energyTest x n).ψ v) atTop (𝓝 (‖v-x‖^2)) := by
  change Tendsto (fun n => ‖v-x‖^2 / (1+fraction n * ‖v-x‖^2)) _ _
  simpa using (tendsto_const_nhds (x := ‖v-x‖^2) (f := atTop (α := ℕ))).div
    (tendsto_const_nhds.add (fraction_limit.mul_const (‖v-x‖^2)) (a := (1:ℝ)))
    (by simp)

theorem energyTest_le (x v : Velocity) (n : ℕ) : (energyTest x n).ψ v ≤ ‖v-x‖^2 :=
  div_le_self (sq_nonneg _) (le_add_of_nonneg_right (mul_nonneg (fraction_range n).1.le
    (sq_nonneg _)))

end Transport
end FengWangKac.Boltzmann
