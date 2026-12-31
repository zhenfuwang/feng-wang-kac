import FengWangKac.BoltzmannHSLxyFlow

/-! # A bounded drift error after the compactness charge -/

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

def residual (b : Angular) (γ ε : ℝ) (p : Observable)
    (a : Control) (f : Velocity → ℝ) (J : ℝ) :=
  max 0 (‖flow (full b γ) a.f p.ψ - flow (full b γ) f p.ψ‖ - ε*(a.cost+1+J))

theorem residual_bound (W : Dynamics b γ) (hε : 0 < ε) (p : Observable) :
    ∃ M, ∀ a f J, Slice f J → residual b γ ε p a f J ≤ M := by
  obtain ⟨K,hK,hb⟩ := sublinear p.regular W.angle W.moment W.soft hε
  refine ⟨K+K,fun a f J hf => max_le (by positivity) ?_⟩
  have hh := hb f _ hf.density hf.fisher
  rw [sq_sqrt hf.nonneg] at hh
  have hl : 1 + a.J^2 ≤ a.cost := a.site.level_le
  linarith [hb _ _ a.site.density a.fisher, mul_le_mul_of_nonneg_left hl hε.le,
    norm_sub_le (flow (full b γ) a.f p.ψ) (flow (full b γ) f p.ψ)]

theorem residual_zero (W : Dynamics b γ) (hε : 0 < ε) (p : Observable)
    (hf : Slice f J) (hv : Tendsto (fun n => velocityL1 (A n).f f) atTop (𝓝 0)) :
    Tendsto (fun n => residual b γ ε p (A n) f J) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => (p.K*angularCost b) * velocityL1 (A n).f f)
      atTop (𝓝 0) := by simpa using hv.const_mul (p.K*angularCost b)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
  unfold residual
  refine (max_eq_left (sub_nonpos.mpr ?_)).symm
  have hl := flow_lip p.regular (A n).site.density hf.density (A n).fisher
    hf.fisher W.angle W.moment W.soft
  rw [sq_sqrt hf.nonneg,mul_left_comm] at hl
  refine hl.trans (le_trans (b := ((A n).J^2+1+(J+1))*ε) ?_ ?_)
  · exact mul_le_mul_of_nonneg_left hn.le (by have := hf.nonneg; positivity)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by
    have hh : 1+(A n).J^2 ≤ (A n).cost := (A n).site.level_le
    linarith) hε.le

end Transport
end FengWangKac.Boltzmann
