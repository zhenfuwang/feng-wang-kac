import FengWangKac.BoltzmannHSLxyLimit

/-! # Deterministic primitive limits and terminal separation -/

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

variable {μ : Measure Ω} {A₂ : ℕ → Ω → ℝ}
open TopologicalSpace Metric

variable {A : ℕ → Control}
variable {a₃ : ℝ → Control}

variable {a₄ : ℝ → Velocity → ℝ} {J₀ : ℝ → ℝ}

variable {H₀ : Realization b γ f P₁ T u K L a₂ a₄ J₀} {W : Dynamics b γ}

def primitive (b : Angular) (γ : ℝ) (f : Velocity → ℝ)
    (g : ℝ → Velocity → ℝ) (ψ : Velocity → ℝ) (t : ℝ) :=
  scalar ψ f + ∫ r in (0:ℝ)..t, flow (full b γ) (g r) ψ

variable (H₀ W)

include H₀ W in
theorem Realization.converges (hL : 0 < L) (p : Observable) (ht : t ∈ Icc 0 T) :
    Tendsto (fun n => track b γ f (a₂ n) p t) atTop (𝓝 (primitive b γ f a₄ p.ψ t)) := by
  have hT := ht.1.trans ht.2
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (H₀.drift_vanish W hT hL p)
  have hi := (H₀.paths.steps n).int (fun a => flow (full b γ) a.f p.ψ) 0
  have hh {s} (hs : s ∈ Icc 0 T) := H₀.limit.drift_interval W p.regular.toProbe hs
  have hg : IntervalIntegrable (driftGap b γ p (a₂ n) a₄) volume 0 T :=
    ((hi T).sub (hh ⟨hT,le_rfl⟩)).norm
  rw [track,primitive,add_sub_add_left_eq_sub,← intervalIntegral.integral_sub (hi t) (hh ht)]
  exact (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
    ((intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (.of_forall (fun _ => norm_nonneg _)) hg).trans_eq (intervalIntegral.integral_of_le hT))

include H₀ W in
theorem Realization.terminal (hT : 0 ≤ T) (hL : 0 < L) :
    K ≤ |primitive b γ f a₄ (P₁ 0).ψ T - u| :=
  ge_of_tendsto' ((H₀.converges W hL (P₁ 0) ⟨hT,le_rfl⟩).sub_const u).abs
    (fun n => (H₀.paths.separated n).le)

include H₀ W in
theorem Realization.observations (hT : 0 ≤ T) (hL : 0 < L) :
    ∀ᵐ t ∂times T, ∀ i, scalar (P₁ i).ψ (a₄ t) = primitive b γ f a₄ (P₁ i).ψ t := by
  filter_upwards [H₀.paths.vanish hT,H₀.limit.almost,H₀.strong,
      (show ∀ᵐ t ∂times T, t ∈ Ioc 0 T from ae_restrict_mem measurableSet_Ioc)] with t he ht hv hh
  intro i
  have hp := H₀.converges W hL (P₁ i) ⟨hh.1.le,hh.2⟩
  have hs := scalar_velocity (P₁ i) (fun n => (a₂ n t).site.density) ht.density hv
  exact (sub_eq_zero.mp (tendsto_nhds_unique (hp.sub hs) (he i))).symm

end Transport
end FengWangKac.Boltzmann
