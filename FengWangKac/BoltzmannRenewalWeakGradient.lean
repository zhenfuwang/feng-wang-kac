import FengWangKac.BoltzmannRenewalGradient

/-! # A local weak integral test for the translated derivative cost -/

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

open Decay HigherOrder HigherOrder.Spacetime
open Continuation.Partial
open scoped ContDiff

/-- A one-sided weak integral test for the gradient potential. -/
def MildGradient (γ : ℝ) (u : ℝ → Velocity → ℝ) (s : ℝ) : Prop :=
  ∀ ε > 0, ∃ t > s, ∃ Z : ℝ → ℝ,
    Measurable Z ∧ (∀ r, 0 ≤ Z r) ∧ TailBound s t Z ε ∧
    ∀ᵐ r ∂volume.restrict (Ioc s t), ContDiff ℝ 1 (u r) ∧ GradientCost γ (u r) (Z r)

theorem MildGradient.turns (h : MildGradient γ u₀ s) (hb : FirstMoment b)
    (hγ : VerySoft γ) : WeakTurnsAt b γ u₀ s := by
  refine ⟨|4*moment b|,abs_nonneg _,fun ε he => ?_⟩
  obtain ⟨t,ht,Z,hm,hz,he',hh⟩ := h ε he
  refine ⟨t,ht,Z,hm,hz,he',?_⟩
  filter_upwards [hh] with r hr
  exact (hr.2.turns hr.1 hb hγ).mono ((show 4*Z r*moment b = 4*moment b*Z r by ring).trans_le
    (mul_le_mul_of_nonneg_right (le_abs_self _) (hz r)))

theorem mild_of_bounded (ht : s < t) (hK : 0 ≤ K)
    (h : ∀ r ∈ Ioc s t, ContDiff ℝ 1 (u₀ r) ∧ GradientCost γ (u₀ r) K) :
    MildGradient γ u₀ s := by
  intro ε hε
  let d := min (t-s) (ε/(K+1))
  have hd : 0 < d := lt_min (sub_pos.mpr ht) (by positivity)
  refine ⟨s+d,lt_add_of_pos_right _ hd,fun _ => K,measurable_const,fun _ => hK,?_,?_⟩
  · intro L hL
    by_cases h' : L < K
    · have hh := measureReal_mono (μ := volume)
        (inter_subset_left (s := Ioc s (s+d)) (t := {r : ℝ | L < K})) measure_Ioc_lt_top.ne
      rw [Real.volume_real_Ioc_of_le (le_add_of_nonneg_right hd.le),add_sub_cancel_left] at hh
      exact (mul_le_mul_of_nonneg_left hh hL.le).trans
        ((mul_le_mul_of_nonneg_right (show L ≤ K+1 by linarith) hd.le).trans
          ((mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity : 0 ≤ K+1)).trans_eq
            (mul_div_cancel₀ _ (by positivity))))
    simp [h',hε.le]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact h r ⟨hr.1,by linarith only [hr.2,show d ≤ t-s from min_le_left _ _]⟩

theorem mild_of_decay (ht : s < t) (hγ : VerySoft γ)
    (h : Spacetime.Uniform (Icc s t) u₀) : MildGradient γ u₀ s := by
  obtain ⟨M,hM,hm⟩ := h 8 2
  refine mild_of_bounded ht (mul_nonneg hM
    (momentCost_nonneg γ zero_le_one polynomialMass_nonneg)) ?_
  intro r hr
  have hh := hm r ⟨hr.1.le,hr.2⟩
  exact ⟨hh.c1,translated_gradient hh hγ⟩

end Renewal
end FengWangKac.Boltzmann
