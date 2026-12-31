import FengWangKac.BoltzmannHSLxsInitial

/-! # Scalar primitive paths built from finitely many step controls -/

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

def track (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (a : ℝ → Control)
    (p : Observable) (t : ℝ) :=
  scalar p.ψ f + ∫ s in (0:ℝ)..t, flow (full b γ) (a s).f p.ψ

def mismatch (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (a : ℝ → Control)
    (p : Observable) (t : ℝ) :=
  min 1 |track b γ f a p t - scalar p.ψ (a t).f|

theorem track_cont (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (ha : Steps a₁) (p : Observable) :
    Continuous (track b γ f a₁ p) :=
  continuous_const.add (intervalIntegral.continuous_primitive
    (ha.int (fun a => flow (full b γ) a.f p.ψ)) 0)

theorem mismatch_int (b : Angular) (γ : ℝ) (f : Velocity → ℝ)
    (ha : Steps a₁) (p : Observable) (s t : ℝ) :
    IntervalIntegrable (mismatch b γ f a₁ p) volume s t := by
  have hi := (track_cont b γ f ha p).intervalIntegrable s t (μ := volume)
  have hh := (hi.sub (ha.int (fun a => scalar p.ψ a.f) s t)).abs
  have hc : IntervalIntegrable (fun _ => (1:ℝ)) volume s t := intervalIntegrable_const
  rw [intervalIntegrable_iff] at hc hh ⊢
  exact hc.inf hh

theorem projected_path (W : Dynamics b γ) (P : Fin k → Observable) (ha : Steps a₁)
    (f : Velocity → ℝ) (t : ℝ) (i : Fin k) :
    (W.project P).path a₁ 0 (sample P f) t i = track b γ f a₁ (P i) t := by
  let e := (ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ)
  have he := e.intervalIntegral_comp_comm (ha.int (W.project P).drift 0 t)
  exact congrArg (fun x => scalar (P i).ψ f + x) he.symm

theorem mismatch_le (W : Dynamics b γ) (P : Fin k → Observable) (ha : Steps a₁)
    (f : Velocity → ℝ) (t : ℝ) (i : Fin k) :
    mismatch b γ f a₁ (P i) t ≤ (W.project P).error a₁ 0 (sample P f) t := by
  rw [mismatch,← projected_path W P ha]
  refine min_le_min le_rfl ?_
  rw [← Real.norm_eq_abs]
  exact norm_le_pi_norm ((W.project P).path a₁ 0 (sample P f) t - (W.project P).obs (a₁ t)) i

end Transport
end FengWangKac.Boltzmann
