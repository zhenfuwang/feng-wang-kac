import FengWangKac.BoltzmannHSLxtFinite

/-! # A sequence with summable deterministic observation errors -/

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

/-- Every member has the same cost bound while the first n errors are
summable in n. The positive terminal separation is fixed. -/
structure Selection (b : Angular) (γ : ℝ) (f : Velocity → ℝ)
    (P : ℕ → Observable) (T u K L : ℝ) (a : ℕ → ℝ → Control) : Prop where
  steps : ∀ n, Steps (a n)
  budget : ∀ n, (∫ t in (0:ℝ)..T, (a n t).cost) ≤ L
  small : ∀ i n, i ≤ n →
    (∫ t in (0:ℝ)..T, mismatch b γ f (a n) (P i) t) ≤ ((2:ℝ)⁻¹)^n
  separated : ∀ n, K < |track b γ f (a n) (P 0) T - u|

theorem select (B : Mixture b γ f I U) (hT : 0 ≤ T) (hM : Budget U T M)
    (P : ℕ → Observable) (hh : 0 < terminalGap B T (P 0) u) :
    ∃ K L a, 0 < K ∧ 0 < L ∧ Selection b γ f P T u K L a := by
  let K := terminalGap B T (P 0) u / 2
  have hK : 0 < K := half_pos hh
  have ht : Tendsto (fun j => K + fraction j * (T*allowance I M)) atTop (𝓝 K) := by
    simpa only [zero_mul,add_zero] using (fraction_limit.mul_const (T*allowance I M)).const_add K
  obtain ⟨j,hj⟩ := (ht.eventually (gt_mem_nhds (half_lt_self hh))).exists
  have hp (n : ℕ) := finite_track B hT hM (fun i : Fin (n+1) => P i.val) 0
    (show 0 < (2:ℝ)^n by positivity) (fraction_range j).1 hK hj
  choose a ha hc hd hv using hp
  refine ⟨K,(fraction j)⁻¹,a,hK,inv_pos.mpr (fraction_range j).1,ha,hc,fun i n hn => ?_,hv⟩
  simpa only [inv_pow] using hd n ⟨i,hn.trans_lt (Nat.lt_succ_self n)⟩

end Transport
end FengWangKac.Boltzmann
