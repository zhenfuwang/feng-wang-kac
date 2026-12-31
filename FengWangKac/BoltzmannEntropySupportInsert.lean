import FengWangKac.BoltzmannEntropySupportProducts

/-! # A finite-particle recurrence for moments of the directing measure -/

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

def allowance (p : Observable) (k : ℕ) (L : ℝ) := (p.M+|L|)*p.M^k

theorem allowance_nn (p : Observable) (k : ℕ) (L : ℝ) :
    0 ≤ allowance p k L := by
  have hh := p.nonneg
  unfold allowance
  positivity

theorem insert_point (f : Velocity → ℝ) (p : Observable) (δ : ℝ)
    (ι : Fin k ↪ Fin n) (V : Configuration n) :
    insertion p ι V ≤ n*(threshold f p+2*δ)*observed p ι V +
      (n:ℝ)*allowance p k (threshold f p+2*δ)*(high f p δ n).indicator (fun _ => (1:ℝ)) V := by
  have hh := observed_nonneg p ι V
  have hs : insertion p ι V ≤ sampleSum p.ψ V * observed p ι V :=
    mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => (p.regular.range _).1)) hh
  by_cases h : V ∈ high f p δ n
  · rw [indicator_of_mem h,mul_one]
    have hm : sampleSum p.ψ V ≤ n*p.M := by
      simpa [sampleSum] using Finset.sum_le_sum
        (fun i (_ : (i : Fin n) ∈ Finset.univ) => (p.regular.range (V i)).2)
    refine hs.trans (sub_le_iff_le_add'.mp ?_)
    rw [← sub_mul]
    have hx := (le_abs_self (-(threshold f p+2*δ))).trans_eq (abs_neg _)
    have hb : sampleSum p.ψ V - n*(threshold f p+2*δ) ≤ n*(p.M+|threshold f p+2*δ|) := by
      linarith only [hm,mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg n)]
    have hp := p.nonneg
    exact (mul_le_mul hb (observed_bound p ι V) hh (by positivity)).trans_eq
      (by unfold allowance; ring)
  rw [indicator_of_notMem h,mul_zero,add_zero]
  exact hs.trans (mul_le_mul_of_nonneg_right (le_of_not_gt h) hh)

theorem insert_at {U₀ : ℝ} (p : Observable) (ι : Fin k ↪ Fin n)
    (hz : Chain b γ g I Z) (hn : 2 ≤ n) (hk : k+1 ≤ n) (ht : 0 ≤ t)
    (he : (∫ V in high f p δ n, Z n t V) ≤ U₀) :
    (1-(k:ℝ)/n)*expect (block Z (k+1) n t) (tensorDensity p.ψ) ≤
      (threshold f p+2*δ)*expect (block Z k n t) (tensorDensity p.ψ) +
        allowance p k (threshold f p+2*δ)*U₀ := by
  let x := Z n t
  let L := threshold f p+2*δ
  let B := allowance p k L
  let D := high f p δ n
  have hm := high_meas f p δ n
  have hl := hz.full_law hn ht
  have hp := observed_int p ι hl.integrable
  have hi := (hp.const_mul (n*L)).add ((hl.integrable.indicator hm).const_mul (n*B))
  obtain ⟨hj,hh⟩ := insert_expect p ι hz hn hk ht
  have hu : (∫ V, insertion p ι V * x V) ≤
      ∫ V, n*L*(observed p ι V*x V)+n*B*D.indicator x V := by
    refine integral_mono_ae hj hi ?_
    filter_upwards [hl.nonneg] with V hv
    refine (mul_le_mul_of_nonneg_right (insert_point f p δ ι V) hv).trans_eq ?_
    change (_ + (n:ℝ)*B*D.indicator (fun _ => (1:ℝ)) V) * x V = _
    by_cases h : V ∈ D
    · rw [indicator_of_mem h,indicator_of_mem h]; unfold L; ring
    rw [indicator_of_notMem h,indicator_of_notMem h]; unfold L; ring
  unfold x D at hu
  rw [hh,integral_add (hp.const_mul _) ((hl.integrable.indicator hm).const_mul _),
    integral_const_mul,integral_const_mul,integral_indicator hm,
    observed_expect p ι hz hn (Nat.le_of_succ_le hk) ht] at hu
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  apply le_of_mul_le_mul_left _ hn'
  rw [← mul_assoc,mul_sub,mul_one,mul_div_cancel₀ _ hn'.ne']
  exact hu.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left he
    (mul_nonneg hn'.le (allowance_nn _ _ _)))).trans_eq (by unfold L; ring))

theorem insert_bound (p : Observable) (ι : Fin k ↪ Fin n)
    (hz : Chain b γ f I Z) (hn : 2 ≤ n) (hk : k+1 ≤ n) (ht : 0 ≤ t)
    (he : (∫ V in high f p δ n, Z n t V) ≤ remainder f δ n) :
    (1-(k:ℝ)/n)*expect (block Z (k+1) n t) (tensorDensity p.ψ) ≤
      (threshold f p+2*δ)*expect (block Z k n t) (tensorDensity p.ψ) +
        allowance p k (threshold f p+2*δ)*remainder f δ n :=
  insert_at p ι hz hn hk ht he

end EntropySupport
end FengWangKac.Boltzmann
