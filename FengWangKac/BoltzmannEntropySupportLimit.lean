import FengWangKac.BoltzmannEntropySupportInsert

/-! # The limiting moment recurrence at the exact initial entropy -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace EntropySupport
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

theorem product_limit (hu : Marginal.Limit Z φ U) (hz : Chain b γ f I Z)
    (ht : 0 ≤ t) (p : Observable) (k : ℕ) :
    Tendsto (fun j => expect (block Z k (φ j) t) (tensorDensity p.ψ))
      atTop (𝓝 (expect (U k t) (tensorDensity p.ψ))) := by
  obtain ⟨hr,_,_,_,_,hb⟩ := p.regular.tensor k
  exact (hu.converges hz k ht).test hr.continuous.measurable hb

theorem product_step_at {U₀ : ℕ → ℝ} (hu : Marginal.Limit Z φ U) (hz : Chain b γ g I Z)
    (ht : 0 ≤ t) (p : Observable) (k : ℕ) (hloss : Tendsto U₀ atTop (𝓝 0))
    (he : ∀ n, 2 ≤ n → (∫ V in high f p δ n, Z n t V) ≤ U₀ n) :
    expect (U (k+1) t) (tensorDensity p.ψ) ≤
      (threshold f p+2*δ)*expect (U k t) (tensorDensity p.ψ) := by
  have hs := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hu.strict.tendsto_atTop
  have hr : Tendsto (fun j => 1-(k:ℝ)/(φ j:ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_const_nhds.div_atTop (a := (k:ℝ)) hs)
  have hl := hr.mul (product_limit hu hz ht p (k+1))
  have hh := ((product_limit hu hz ht p k).const_mul (threshold f p+2*δ)).add
    ((hloss.comp hu.strict.tendsto_atTop).const_mul
      (allowance p k (threshold f p+2*δ)))
  rw [one_mul] at hl
  rw [mul_zero,add_zero] at hh
  refine le_of_tendsto_of_tendsto hl hh ?_
  filter_upwards [large hu.strict k] with j hj
  exact insert_at p (Fin.castLEEmb (Nat.le_of_succ_le hj.2)) hz hj.1 hj.2 ht
    (he _ hj.1)

theorem product_step (hu : Marginal.Limit Z φ U) (hz : Chain b γ f I Z)
    (ht : 0 ≤ t) (p : Observable) (k : ℕ) (hd : 0 < δ)
    (he : ∀ n, 2 ≤ n → (∫ V in high f p δ n, Z n t V) ≤ remainder f δ n) :
    expect (U (k+1) t) (tensorDensity p.ψ) ≤
      (threshold f p+2*δ)*expect (U k t) (tensorDensity p.ψ) :=
  product_step_at hu hz ht p k (remainder_limit f hd) he

theorem sharp_step (hu : Marginal.Limit Z φ U) (hz : Chain b γ f I Z)
    (ht : 0 ≤ t) (p : Observable) (k : ℕ)
    (he : ∀ δ > 0, ∀ n, 2 ≤ n → (∫ V in high f p δ n, Z n t V) ≤ remainder f δ n) :
    expect (U (k+1) t) (tensorDensity p.ψ) ≤
      threshold f p*expect (U k t) (tensorDensity p.ψ) := by
  have hl := (tendsto_const_nhds (x := threshold f p)).add (fraction_limit.const_mul 2)
  rw [mul_zero,add_zero] at hl
  exact ge_of_tendsto' (hl.mul_const _) fun n =>
    product_step hu hz ht p k (fraction_range n).1 (he _ (fraction_range n).1)

end EntropySupport
end FengWangKac.Boltzmann
