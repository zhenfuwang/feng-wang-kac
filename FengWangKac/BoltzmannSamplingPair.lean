import FengWangKac.BoltzmannRenewalFiniteTest
import FengWangKac.BoltzmannHSLtEmpirical

/-! # Narrow pair convergence identifies every two-particle cluster density -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Renewal
open EntropySupport
open MeasureTheory
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type} {Ω : Type} [MeasurableSpace Ω]
variable {K L M T R C D ε η δ r s t u : ℝ} {y z v w : E}


open Transport Continuation Continuation.Viscosity Continuation.Viscosity.Comparison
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
variable {x₂ y₂ z₂ : State n} {V : Configuration n} {D₁ : Set (Configuration n)}
variable {F₂ G₂ H₂ : Configuration n → ℝ} {E₀ : Set Velocity}
variable {ℓ : ℝ} {ξ : Velocity → ℝ}
variable {q N x y z ξ₁ : ℝ}
variable {v₃ : ℝ → Velocity → ℝ}
open Continuation.Partial.Smoothing
open Continuation.Partial PairLimit
namespace Sampling

theorem equality {F G : Configuration k → ℝ} (hF : Integrable F) (hG : Integrable G)
    (h : ∀ P : Configuration k → ℝ, Measurable P → (∀ V, ‖P V‖ ≤ 1) →
      expect F P = expect G P) : F =ᵐ[volume] G := by
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hF hG fun s hs _ => ?_
  let J : Configuration k → ℝ := s.indicator (fun _ => 1)
  have hm : Measurable J := measurable_const.indicator hs
  have hb (W : Configuration k) : ‖J W‖ ≤ 1 := by
    simp only [J,Set.indicator]; split <;> simp
  have hh (B : Configuration k → ℝ) : expect B J = ∫ W in s, B W := by
    rw [← integral_indicator hs]
    exact integral_congr_ae (ae_of_all _ fun W => by
      simp only [J,Set.indicator]; split <;> simp)
  exact (hh F).symm.trans ((h J hm hb).trans (hh G))

def join (p : Pair) : Configuration 2 := ![p.1,p.2]

theorem pair_eq (hu : Marginal.Limit Z φ U) (hz : Chain b γ f I Z) (hs : 0 ≤ s)
    (hd : Density (u₀ s)) (hp : PairConvergence Z u₀ s) :
    U 2 s =ᵐ[volume] tensorDensity (u₀ s) := by
  refine equality ((hu.hierarchy hz).law 2 s hs).integrable
    (tensorDensity_integrable hd.integrable) fun P hm hb => ?_
  have hc : Continuous join := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  have ht : PairLimit.Test (P ∘ join) 1 :=
    ⟨hm.comp hc.measurable,zero_le_one,fun p => by simpa using hb (join p)⟩
  have he := tendsto_nhds_unique (hu.mean hz hs ht)
    ((hp _ _ ht).comp hu.strict.tendsto_atTop)
  rw [← PairLimit.Comparison.read_tensor hd.mass] at he
  have hr : PairLimit.Comparison.read (P ∘ join) = P := by
    funext V
    change P (join (extract 0 1 V)) = P V
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [hr] at he
  have he' := mul_left_cancel₀ (by norm_num : (1:ℝ)/2 ≠ 0) he
  refine he'.trans ?_
  exact integral_congr_ae (Eventually.of_forall fun W => mul_comm _ _)

end Sampling
end Renewal
end FengWangKac.Boltzmann
