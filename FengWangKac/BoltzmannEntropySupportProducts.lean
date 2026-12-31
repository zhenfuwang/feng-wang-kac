import FengWangKac.BoltzmannEntropySupportTail

/-! # Insertion of an unobserved label into a product observable -/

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

variable {ι : Fin k ↪ Fin n} {j : Fin n}

def observed (p : Observable) (ι : Fin k ↪ Fin n) (V : Configuration n) :=
  tensorDensity p.ψ (Marginal.select ι V)

theorem observed_nonneg (p : Observable) (ι : Fin k ↪ Fin n) (V : Configuration n) :
    0 ≤ observed p ι V :=
  tensorDensity_nonneg (fun v => (p.regular.range v).1) _

theorem observed_bound (p : Observable) (ι : Fin k ↪ Fin n) (V : Configuration n) :
    observed p ι V ≤ p.M^k := by
  unfold observed tensorDensity
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    (Finset.prod_le_prod (s := Finset.univ)
      (f := fun i => p.ψ (Marginal.select ι V i)) (g := fun _ => p.M)
      (fun i _ => (p.regular.range _).1) (fun i _ => (p.regular.range _).2))

theorem observed_insert (p : Observable) (hj : j ∈ outside ι) (V : Configuration n) :
    observed p (Marginal.prepend ι hj) V = p.ψ (V j)*observed p ι V := by
  unfold observed tensorDensity
  rw [Fin.prod_univ_succ]
  simp only [Marginal.select,Function.comp_apply,Marginal.prepend,Function.Embedding.coeFn_mk,
    Fin.cons_zero,Fin.cons_succ]

theorem observed_int (p : Observable) (ι : Fin k ↪ Fin n) (hi : Integrable F₂) :
    Integrable (fun V => observed p ι V * F₂ V) := by
  obtain ⟨hr,_,R,_,_,hb⟩ := p.regular.tensor k
  exact hi.bdd_mul (hr.continuous.comp (select_regular ι).continuous).aestronglyMeasurable
    ⟨R,fun _ => hb _⟩

theorem observed_expect (p : Observable) (ι : Fin k ↪ Fin n)
    (hz : Chain b γ f I Z) (hn : 2 ≤ n) (hk : k ≤ n) (ht : 0 ≤ t) :
    (∫ V, observed p ι V * Z n t V) = expect (block Z k n t) (tensorDensity p.ψ) := by
  obtain ⟨hr,_⟩ := p.regular.tensor k
  exact hz.expect_select hn hk ht ι hr.continuous.measurable

def insertion (p : Observable) (ι : Fin k ↪ Fin n) (V : Configuration n) :=
  (∑ j ∈ outside ι, p.ψ (V j)) * observed p ι V

theorem insert_expect (p : Observable) (ι : Fin k ↪ Fin n)
    (hz : Chain b γ f I Z) (hn : 2 ≤ n) (hk : k+1 ≤ n) (ht : 0 ≤ t) :
    Integrable (fun V => insertion p ι V * Z n t V) ∧
      (∫ V, insertion p ι V * Z n t V) =
        ((n:ℝ)-k)*expect (block Z (k+1) n t) (tensorDensity p.ψ) := by
  have hi (j : Fin n) (hj : j ∈ outside ι) :
      Integrable (fun V => p.ψ (V j)*observed p ι V*Z n t V) := by
    simp_rw [← observed_insert p hj]
    exact observed_int p _ (hz.full_law hn ht).integrable
  simp only [insertion,Finset.sum_mul]
  refine ⟨integrable_finset_sum _ hi,?_⟩
  rw [integral_finset_sum _ hi]
  have he (j : Fin n) (hj : j ∈ outside ι) :
      (∫ V, p.ψ (V j)*observed p ι V*Z n t V) =
        expect (block Z (k+1) n t) (tensorDensity p.ψ) := by
    simp_rw [← observed_insert p hj]
    exact observed_expect p _ hz hn hk ht
  rw [Finset.sum_congr (s₂ := outside ι) rfl he,Finset.sum_const,nsmul_eq_mul,
    outside_card,Nat.cast_sub (Nat.le_of_succ_le hk)]

end EntropySupport
end FengWangKac.Boltzmann
