import FengWangKac.BoltzmannHSLxtTrack

/-! # Deterministic selections for an increasing countable family of probes -/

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

/-- An exceptional scalar observation at time T. -/
def terminalGap (B : Mixture b γ f I U) (T : ℝ) (p : Observable) (u : ℝ) :=
  ∫ ω, min 1 |scalar p.ψ ((B.mix T).f ω) - u| ∂(B.mix T).μ

theorem exists_control (B : Mixture b γ f I U) (hT : 0 ≤ T) (hM : Budget U T M) :
    Nonempty Control := by
  have he : Expected volume (fun V => quartic V * U 1 (max 0 0) V) M := by
    rw [max_self]
    exact hM 0 ⟨le_rfl,hT⟩
  obtain ⟨_,_,hh⟩ := lift_controls (B.mix 0) he
  obtain ⟨_,a,_⟩ := hh.exists
  exact ⟨a⟩

theorem finite_track (B : Mixture b γ f I U) (hT : 0 ≤ T) (hM : Budget U T M)
    (P : Fin k → Observable) (j : Fin k) (hL : 0 < L) (hη : 0 < η) (hK : 0 < K)
    (hh : K + η*(T*allowance I M) < terminalGap B T (P j) u) :
    ∃ a, Steps a ∧ (∫ t in (0:ℝ)..T, (a t).cost) ≤ η⁻¹ ∧
      (∀ i, (∫ t in (0:ℝ)..T, mismatch b γ f a (P i) t) ≤ L⁻¹) ∧
      K < |track b γ f a (P j) T - u| := by
  haveI : Nonempty Control := exists_control B hT hM
  obtain ⟨_,_,hb⟩ := projected_bound B hM P
  obtain ⟨a,ha,hc,hd,ht⟩ := Cloud.choose_path j u hT hL hη hK hb
    (projected_stable B hM P) (projected_initial B hM P) hh
  rw [projected_path _ _ ha] at ht
  refine ⟨a,ha,hc,fun i => ?_,ht⟩
  refine le_trans ?_ hd
  exact intervalIntegral.integral_mono_on hT (mismatch_int b γ f ha (P i) _ _)
    (((dynamics B).project P).error_int ha _ _ _ _)
    (fun t _ => mismatch_le (dynamics B) P ha f t i)

end Transport
end FengWangKac.Boltzmann
