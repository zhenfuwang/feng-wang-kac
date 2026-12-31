import FengWangKac.BoltzmannEntropySupportWitness

/-! # Cancellation in a pair of saturated observables -/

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

def factor (δ x : ℝ) := (1+δ*x)⁻¹

theorem factor_range (hd : 0 < δ) (ha : 0 ≤ a) : factor δ a ∈ Icc (0:ℝ) 1 :=
  ⟨by unfold factor; positivity, inv_le_one_of_one_le₀
    (le_add_of_nonneg_right (mul_nonneg hd.le ha))⟩

theorem factor_sub (hd : δ ∈ Ioc (0:ℝ) 1) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    |factor δ a - factor δ c| ≤ |a-c| := by
  have hδ := hd.1
  have h : factor δ a - factor δ c = δ*(c-a)/((1+δ*a)*(1+δ*c)) := by
    unfold factor
    field_simp
    ring
  have h₁ := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (mul_nonneg hδ.le ha) : 1 ≤ 1+δ*a)
    (le_add_of_nonneg_right (mul_nonneg hδ.le hc) : 1 ≤ 1+δ*c)
  rw [h,abs_div,abs_mul,abs_of_pos hδ,abs_sub_comm c,
    abs_of_pos (zero_lt_one.trans_le h₁)]
  exact (div_le_self (by positivity) h₁).trans (mul_le_of_le_one_left (abs_nonneg _) hd.2)

theorem factor_pair (hd : δ ∈ Ioc (0:ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ B₁)
    (hc : 0 ≤ c) (hD : 0 ≤ d) :
    |factor δ c * factor δ a - factor δ d * factor δ B₁| ≤ |c-d| + |a-B₁| := by
  rw [show factor δ c * factor δ a - factor δ d * factor δ B₁ =
    (factor δ c - factor δ d)*factor δ a + factor δ d*(factor δ a-factor δ B₁) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg (factor_range hd.1 ha).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (factor_range hd.1 ha).2).trans
      (factor_sub hd hc hD)
  rw [abs_mul,abs_of_nonneg (factor_range hd.1 hD).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (factor_range hd.1 hD).2).trans
    (factor_sub hd ha hb)

theorem pair_bound (hd : δ ∈ Ioc (0:ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ B₁)
    (hc : 0 ≤ c) (hD : 0 ≤ d) :
    |soften δ c + soften δ d - (soften δ a + soften δ B₁)| ≤
      |c+d-(a+B₁)| + |c-a| * (|c-d| + |a-B₁|) := by
  have he : soften δ c + soften δ d - (soften δ a + soften δ B₁) =
      (c+d-(a+B₁))*(factor δ d * factor δ B₁) +
      (c-a)*(factor δ c * factor δ a - factor δ d * factor δ B₁) := by
    rw [show soften δ c + soften δ d - (soften δ a + soften δ B₁) =
        (soften δ c-soften δ a) + (soften δ d-soften δ B₁) by ring,
      soften_sub hd.1 hc ha,soften_sub hd.1 hD hb]
    simp only [factor,div_eq_mul_inv,mul_inv]
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · have hs := factor_range hd.1 hD
    have ht := factor_range hd.1 hb
    rw [abs_mul,abs_of_nonneg (mul_nonneg hs.1 ht.1)]
    exact mul_le_of_le_one_right (abs_nonneg _) ((mul_le_of_le_one_right hs.1 ht.2).trans hs.2)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (factor_pair hd ha hb hc hD) (abs_nonneg _)

end EntropySupport
end FengWangKac.Boltzmann
