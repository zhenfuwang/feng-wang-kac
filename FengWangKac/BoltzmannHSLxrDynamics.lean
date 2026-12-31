import FengWangKac.BoltzmannHSLxrObserve

/-! # Finite-dimensional projections of single-site Boltzmann observables -/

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

structure Dynamics (b : Angular) (γ : ℝ) : Prop where
  angle : First b
  soft : VerySoft γ
  moment : FirstMoment b

theorem dynamics (B : Mixture b γ f I U) : Dynamics b γ :=
  ⟨B.angle,B.soft,B.moment⟩

variable (W : Dynamics b γ)

def sample (P : Fin k → Observable) (f : Velocity → ℝ) : Fin k → ℝ :=
  fun i => scalar (P i).ψ f

def push (b : Angular) (γ : ℝ) (P : Fin k → Observable) (f : Velocity → ℝ) : Fin k → ℝ :=
  fun i => flow (full b γ) f (P i).ψ

theorem sample_bound (P : Fin k → Observable) (hf : Density f) :
    ‖sample P f‖ ≤ ∑ i, (P i).M := by
  have hm (i : Fin k) (_ : i ∈ Finset.univ) := (P i).nonneg
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg hm)).mpr fun i => ?_
  exact ((P i).bound_scalar hf).trans (Finset.single_le_sum hm (Finset.mem_univ _))

include W in
theorem Dynamics.push_bound (P : Fin k → Observable) (hε : 0 < ε) :
    ∃ L, 0 ≤ L ∧ ∀ a : Control, ‖push b γ P a.f‖ ≤ L + ε * a.cost := by
  choose L hL h using fun i =>
    sublinear (P i).regular W.angle W.moment W.soft hε
  have hh (i : Fin k) (_ : i ∈ Finset.univ) := hL i
  refine ⟨∑ i, L i,Finset.sum_nonneg hh,fun a => ?_⟩
  refine (pi_norm_le_iff_of_nonneg (add_nonneg (Finset.sum_nonneg hh)
    (mul_nonneg hε.le a.nonneg))).mpr fun i => ?_
  exact (h i a.f a.J a.site.density a.fisher).trans (add_le_add
    (Finset.single_le_sum hh (Finset.mem_univ i))
    (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left zero_le_one).trans a.site.level_le)
      hε.le))

def Dynamics.project (W : Dynamics b γ) (P : Fin k → Observable) :
    Coordinates Control (Fin k → ℝ) where
  obs a := sample P a.f
  drift a := push b γ P a.f
  cost := Control.cost
  nonneg := Control.nonneg
  bound := ⟨_,Finset.sum_nonneg (fun i _ => (P i).nonneg),fun a => sample_bound _ a.site.density⟩
  sublinear _ hε := W.push_bound P hε

end Transport
end FengWangKac.Boltzmann
