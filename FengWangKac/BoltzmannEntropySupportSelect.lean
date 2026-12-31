import FengWangKac.BoltzmannEntropySupportCloud

/-! # Finite and countable path selection inside the entropy sublevel -/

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

theorem finite_legal (B : Mixture b γ f I U) (hB : Supported B) (hT : 0 ≤ T) (hM : Budget U T M)
    (P : Fin k → Observable) (j : Fin k) (hL : 0 < L) (hη : 0 < η) (hK : 0 < K)
    (hh : K + η*(T*Transport.allowance I M) < terminalGap B T (P j) u) :
    ∃ a, Steps a ∧ (∫ t in (0:ℝ)..T, (a t).cost) ≤ η⁻¹ ∧
      (∀ i, (∫ t in (0:ℝ)..T, mismatch b γ f a (P i) t) ≤ L⁻¹) ∧
      K < |track b γ f a (P j) T - u| ∧ (∀ t, Gibbs f (a t).f) := by
  haveI : Nonempty (Legal f) := legal_exists hB hT hM
  let X := cloud B hB hM P
  obtain ⟨R,D,hb⟩ := projected_bound B hM P
  have hb' : X.Bounded R D := ⟨hb.obs,hb.drift,hb.radius,hb.positive⟩
  have hs' : X.Stable (fun _ => 1) := by
    have hs := projected_stable B hM P
    refine ⟨hs.regular,fun c hc n => ?_⟩
    have h := hs.weighted c hc n
    exact ⟨h.regular,h.evolves.derivative,h.evolves.continuous⟩
  obtain ⟨a,ha,hc,hd,ht⟩ := Cloud.choose_path (y₀ := sample P f) j u hT hL hη hK hb'
    hs' (projected_initial B hM P) hh
  let a' (t : ℝ) := (a t).val
  have ha : Steps a' := legal_steps ha
  change K < |((dynamics B).project P).path a' 0 (sample P f) T j - u| at ht
  change (∫ t in (0:ℝ)..T, ((dynamics B).project P).error a' 0 (sample P f) t) ≤ L⁻¹ at hd
  rw [projected_path _ _ ha] at ht
  refine ⟨a',ha,hc,fun i => ?_,ht,fun t => (a t).property⟩
  refine le_trans ?_ hd
  exact intervalIntegral.integral_mono_on hT (mismatch_int b γ f ha (P i) _ _)
    (((dynamics B).project P).error_int ha _ _ _ _)
    (fun t _ => mismatch_le (dynamics B) P ha f t i)

theorem select_legal (B : Mixture b γ f I U) (hB : Supported B) (hT : 0 ≤ T) (hM : Budget U T M)
    (P : ℕ → Observable) (hh : 0 < terminalGap B T (P 0) u) :
    ∃ K L a, 0 < K ∧ 0 < L ∧ Selection b γ f P T u K L a ∧
      ∀ n t, Gibbs f (a n t).f := by
  let K := terminalGap B T (P 0) u / 2
  have hK : 0 < K := half_pos hh
  have ht : Tendsto (fun j => K + fraction j * (T*Transport.allowance I M)) atTop (𝓝 K) := by
    simpa only [zero_mul,add_zero] using (fraction_limit.mul_const (T*Transport.allowance I M)).const_add K
  obtain ⟨j,hj⟩ := (ht.eventually (gt_mem_nhds (half_lt_self hh))).exists
  have hp (n : ℕ) := finite_legal B hB hT hM (fun i : Fin (n+1) => P i.val) 0
    (show 0 < (2:ℝ)^n by positivity) (fraction_range j).1 hK hj
  choose a ha hc hd hv hg using hp
  refine ⟨K,(fraction j)⁻¹,a,hK,inv_pos.mpr (fraction_range j).1,⟨ha,hc,fun i n hn => ?_,hv⟩,hg⟩
  simpa only [inv_pow] using hd n ⟨i,hn.trans_lt (Nat.lt_succ_self n)⟩

end EntropySupport
end FengWangKac.Boltzmann
