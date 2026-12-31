import FengWangKac.BoltzmannHSLxwStrong

/-! # From the compactness charge to integrated total variation convergence -/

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

theorem Selection.expected (h : Selection b γ f P₁ T u K L a₂) (hT : 0 ≤ T) (n : ℕ) :
    Expected (times T) (fun t => (a₂ n t).cost) L :=
  ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
    ((h.steps n).int Control.cost 0 T),by simpa [intervalIntegral.integral_of_le hT] using h.budget n⟩

theorem Selection.estimated (h : Selection b γ f P₁ T u K L a₂)
    (hT : 0 ≤ T) (hε : 0 < ε) (m n : ℕ) :
    dist ((h.steps m).state T) ((h.steps n).state T) ≤
      (∫ t, excess ε (a₂ m t) (a₂ n t) ∂times T) + ε*(L+L) := by
  have hc := ((h.expected hT m).add (h.expected hT n)).scale hε.le
  rw [Steps.distance]
  refine (integral_mono ((h.steps m).tv_int (h.steps n) T)
    (((h.steps m).deficit (h.steps n) T hε).add hc.integrable) fun t => ?_).trans ?_
  · simp only [Pi.add_apply]
    exact sub_le_iff_le_add.mp (le_max_right _ _)
  rw [integral_add' ((h.steps m).deficit (h.steps n) T hε) hc.integrable]
  exact add_le_add le_rfl hc.le

theorem Selection.cauchy (h : Selection b γ f P₁ T u K L a₂) (hT : 0 ≤ T) (hL : 0 < L)
    (hP : CompleteList P₁)
    (hc : ∀ᵐ t ∂times T, ∀ i, CauchySeq (fun n => scalar (P₁ i).ψ (a₂ n t).f)) :
    CauchySeq (fun n => (h.steps n).state T) := by
  refine Metric.cauchySeq_iff.mpr fun δ hδ => ?_
  let ε := δ/2/(L+L)
  have hε : 0 < ε := by unfold ε; positivity
  let z (p : ℕ × ℕ) (t : ℝ) := excess ε (a₂ p.1 t) (a₂ p.2 t)
  have ht : Tendsto (fun p => ∫ t, z p t ∂times T) atTop (𝓝 0) := by
    rw [← integral_zero (μ := times T) (G := ℝ)]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (2:ℝ))
      (.of_forall fun p => ((h.steps p.1).deficit (h.steps p.2) T hε).aestronglyMeasurable)
      (.of_forall fun p => .of_forall fun t => ?_) (integrable_const _) ?_
    · have hp : 0 ≤ z p t := le_max_left _ _
      rw [Real.norm_of_nonneg hp]
      exact excess_le hε _ _
    exact hc.mono fun t hct => hP.excess_zero (A := fun n => a₂ n t) hε hct
  obtain ⟨p,hp⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (half_pos hδ)))
  refine ⟨max p.1 p.2,fun m hm n hn => ?_⟩
  have hu := hp (m,n) ⟨(le_max_left _ _).trans hm,(le_max_right _ _).trans hn⟩
  refine (h.estimated hT hε m n).trans_lt ?_
  have hv : ε*(L+L) = δ/2 := div_mul_cancel₀ _ (by positivity)
  rw [hv]
  exact (add_lt_add_of_lt_of_le hu le_rfl).trans_eq (add_halves _)

end Transport
end FengWangKac.Boltzmann
