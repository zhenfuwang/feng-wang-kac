import FengWangKac.BoltzmannHSLxyTransfer

/-! # Strong convergence in time of each tested collision drift -/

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

def driftGap (b : Angular) (γ : ℝ) (p : Observable) (a : ℝ → Control)
    (g : ℝ → Velocity → ℝ) (t : ℝ) :=
  ‖flow (full b γ) (a t).f p.ψ - flow (full b γ) (g t) p.ψ‖

def integralCharge (T : ℝ) (J : ℝ → ℝ) := ∫ t, 1 + J t ∂times T

variable (H₀ W)

include H₀ W in
theorem Realization.gap_bound (hT : 0 ≤ T) (p : Observable) (hε : 0 < ε) (n : ℕ) :
    (∫ t, driftGap b γ p (a₂ n) a₄ t ∂times T) ≤
      (∫ t, residual b γ ε p (a₂ n t) (a₄ t) (J₀ t) ∂times T) +
        ε*(L + integralCharge T J₀) := by
  have hi := (H₀.paths.steps n).int (fun a => flow (full b γ) a.f p.ψ) 0 T
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT] at hi
  have hv : Integrable (driftGap b γ p (a₂ n) a₄) (times T) :=
    (hi.sub (H₀.limit.drift_int W p.regular.toProbe)).norm
  obtain ⟨M,hM⟩ := residual_bound W hε p
  let G t := residual b γ ε p (a₂ n t) (a₄ t) (J₀ t)
  have hg : Integrable G (times T) := by
    refine (integrable_const M).mono' (H₀.residual_meas _ _ _ p n).aestronglyMeasurable ?_
    filter_upwards [H₀.limit.almost] with t ht
    rw [Real.norm_of_nonneg (show 0 ≤ G t from le_max_left _ _)]
    exact hM _ _ _ ht

  have hd : Expected (times T) (fun t => 1+J₀ t) (integralCharge T J₀) :=
    ⟨(integrable_const _).add H₀.limit.total,le_rfl⟩
  have hh := ((H₀.paths.expected hT n).add hd).scale hε.le
  refine (integral_mono hv (hg.add hh.integrable) (fun t => ?_)).trans ?_
  · simp only [Pi.add_apply,← add_assoc]
    exact sub_le_iff_le_add.mp (le_max_right _ _)
  rw [integral_add' hg hh.integrable]
  exact add_le_add le_rfl hh.le

include H₀ W in
theorem Realization.drift_vanish (hT : 0 ≤ T) (hL : 0 < L) (p : Observable) :
    Tendsto (fun n => ∫ t, driftGap b γ p (a₂ n) a₄ t ∂times T) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hh : 0 ≤ integralCharge T J₀ :=
    integral_nonneg_of_ae (H₀.limit.almost.mono (fun _ ht => add_nonneg zero_le_one ht.nonneg))
  let ε := δ/2/(L+integralCharge T J₀)
  have hε : 0 < ε := by unfold ε; positivity
  filter_upwards [(H₀.residual_vanish W hε p).eventually (gt_mem_nhds (half_pos hδ))] with n hn
  have hp : 0 ≤ ∫ t, driftGap b γ p (a₂ n) a₄ t ∂times T :=
    integral_nonneg fun _ => norm_nonneg _
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hp]
  refine (H₀.gap_bound W hT p hε n).trans_lt ?_
  rw [show ε*(L+integralCharge T J₀) = δ/2 from div_mul_cancel₀ _ (by positivity)]
  exact (add_lt_add_of_lt_of_le hn le_rfl).trans_eq (add_halves δ)

end Transport
end FengWangKac.Boltzmann
