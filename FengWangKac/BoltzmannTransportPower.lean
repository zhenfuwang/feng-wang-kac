import FengWangKac.BoltzmannTransportConservative

/-! # Bounded smooth observables for moments of arbitrary even order -/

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

theorem power_difference (ha : a ∈ Icc 0 M) (hc : c ∈ Icc 0 M) (n : ℕ) :
    |a^(n+1) - c^(n+1)| ≤ (n+1:ℝ)*M^n*|a-c| := by
  have hM := ha.1.trans ha.2
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show a^(n+1+1) - c^(n+1+1) = a*(a^(n+1)-c^(n+1))+c^(n+1)*(a-c) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg ha.1,abs_of_nonneg (pow_nonneg hc.1 _)]
    exact (add_le_add (mul_le_mul ha.2 ih (abs_nonneg _) hM)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.1 hc.2 _) (abs_nonneg _))).trans_eq
      (by push_cast; ring)

def Observable.power (p : Observable) (n : ℕ) : Observable where
  ψ := fun v => p.ψ v ^ (n+1)
  K := (n+1:ℝ)*p.M^n*p.K
  M := p.M^(n+1)
  regular := by
    have h₀ := p.nonneg
    have h₁ := p.regular.nonneg
    refine ⟨⟨p.regular.meas.pow_const _,by positivity,fun v w => ?_⟩,
      p.regular.regular.pow _,fun v => ⟨pow_nonneg (p.regular.range v).1 _,
        pow_le_pow_left₀ (p.regular.range v).1 (p.regular.range v).2 _⟩⟩
    rw [mul_assoc]
    exact (power_difference (p.regular.range v) (p.regular.range w) n).trans
      (mul_le_mul_of_nonneg_left (p.regular.bound v w) (by positivity))

def truncation (n j : ℕ) := (energyTest 0 j).power n

theorem truncation_le (n j : ℕ) (v : Velocity) :
    (truncation n j).ψ v ≤ (‖v‖^2)^(n+1) := by
  have hi := energyTest_le 0 v j
  rw [sub_zero] at hi
  exact pow_le_pow_left₀ ((energyTest 0 j).regular.range _).1 hi _

theorem truncation_limit (n : ℕ) (v : Velocity) :
    Tendsto (fun j => (truncation n j).ψ v) atTop (𝓝 ((‖v‖^2)^(n+1))) := by
  have hl := (energyTest_limit 0 v).pow (n+1)
  rw [sub_zero] at hl
  exact hl

theorem truncation_diff (j : ℕ) (v w : Velocity) :
    |(energyTest 0 j).ψ v - (energyTest 0 j).ψ w| ≤ (‖v‖+‖w‖)*‖v-w‖ := by
  have hd := (fraction_range j).1
  change |soften _ (‖v-0‖^2) - soften _ (‖w-0‖^2)| ≤ _
  rw [sub_zero,sub_zero,soften_sub hd (sq_nonneg _) (sq_nonneg _),abs_div,
    abs_of_pos (by positivity : 0 < (1+fraction j*‖v‖^2)*(1+fraction j*‖w‖^2))]
  refine (div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity)))).trans ?_
  simpa using square_distance v w 0

end Transport
end FengWangKac.Boltzmann
