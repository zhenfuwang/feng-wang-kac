import FengWangKac.BoltzmannTransportPower

/-! # Cancellation of the first variation of every truncated power -/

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

variable {a' b' c' d' : ℝ}

def coefficient : ℕ → ℝ
  | 0 => 16
  | n+1 => coefficient n + 4*(n+1:ℝ) + 16 + 4*(n+1:ℝ)

theorem coefficient_nn (n : ℕ) : 0 ≤ coefficient n := by
  induction n with
  | zero => norm_num [coefficient]
  | succ n ih => rw [coefficient]; positivity

theorem power_mixed (ha : a' ∈ Icc 0 M) (hb : b' ∈ Icc 0 M)
    (he : |a'-b'| * |c'-d'| ≤ 4*M*K) (n : ℕ) :
    |(a'^(n+1)-b'^(n+1))*(c'-d')| ≤ 4*(n+1:ℝ)*M^(n+1)*K := by
  have hM := ha.1.trans ha.2
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_right (power_difference ha hb n) (abs_nonneg _)).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (n+1:ℝ)*M^n)).trans_eq (by ring)

theorem power_cancellation (ha : a' ∈ Icc 0 M) (hb : b' ∈ Icc 0 M)
    (hc : c' ∈ Icc 0 M) (hd : d' ∈ Icc 0 M)
    (hs : |c'+d'-(a'+b')| ≤ 16*K) (h₁ : |d'-b'| * |d'-c'| ≤ 4*M*K)
    (h₂ : |b'-a'| * |d'-b'| ≤ 4*M*K) (n : ℕ) :
    |c'^(n+1)+d'^(n+1)-(a'^(n+1)+b'^(n+1))| ≤ coefficient n*M^n*K := by
  induction n with
  | zero => simpa [coefficient] using hs
  | succ n ih =>
    have ht := power_mixed hd hb h₁ n
    have hu := power_mixed hb ha h₂ n
    rw [show c'^(n+1+1)+d'^(n+1+1)-(a'^(n+1+1)+b'^(n+1+1)) =
      c'*(c'^(n+1)+d'^(n+1)-(a'^(n+1)+b'^(n+1)))+
      (d'^(n+1)-b'^(n+1))*(d'-c')+
      a'^(n+1)*(c'+d'-(a'+b'))+
      (b'^(n+1)-a'^(n+1))*(d'-b') by ring]
    refine (abs_add_le _ _).trans ((add_le_add
      ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add (show _ ≤ M*(coefficient n*M^n*K) from ?_) ht)) (show _ ≤ M^(n+1)*(16*K) from ?_))) hu).trans_eq ?_)
    · rw [abs_mul,abs_of_nonneg hc.1]
      exact mul_le_mul hc.2 ih (abs_nonneg _) (hc.1.trans hc.2)
    · rw [abs_mul,abs_of_nonneg (pow_nonneg ha.1 _)]
      exact mul_le_mul (pow_le_pow_left₀ ha.1 ha.2 _) hs (abs_nonneg _)
        (pow_nonneg (ha.1.trans ha.2) _)
    rw [coefficient]
    ring

end Transport
end FengWangKac.Boltzmann
