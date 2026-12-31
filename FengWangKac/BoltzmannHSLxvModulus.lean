import FengWangKac.BoltzmannHSLxvErrors

/-! # A common time modulus for each projected primitive -/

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
variable {f g ψ : Velocity → ℝ} {p : Pair}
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

variable (h : Selection b γ f P₁ T u K L a₂) (W : Dynamics b γ)

include h W in
theorem Selection.forward (p : Observable) (hε : 0 < ε) :
    ∃ M, 0 ≤ M ∧ ∀ n, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc s T,
      ‖track b γ f (a₂ n) p t - track b γ f (a₂ n) p s‖ ≤ M*(t-s)+ε*L := by
  obtain ⟨M,hM,hm⟩ := sublinear p.regular W.angle W.moment W.soft hε
  refine ⟨M,hM,fun n s hs t ht => ?_⟩
  let F (a : Control) := flow (full b γ) a.f p.ψ
  have hi := (h.steps n).int F
  have hc := (h.steps n).int Control.cost
  change ‖scalar p.ψ f + (∫ r in (0:ℝ)..t, F (a₂ n r)) - (scalar p.ψ f + ∫ r in (0:ℝ)..s, F (a₂ n r))‖ ≤ _
  rw [add_sub_add_left_eq_sub,← intervalIntegral.integral_add_adjacent_intervals
    (hi 0 s) (hi s t),add_sub_cancel_left]
  have hh : IntervalIntegrable (fun _ => M) volume s t := intervalIntegrable_const
  have hh' := (hc s t).const_mul ε
  refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
    ((intervalIntegral.integral_mono_on ht.1 (hi s t).norm (hh.add hh') ?_).trans ?_)
  · intro r _
    exact (hm _ _ (a₂ n r).site.density (a₂ n r).fisher).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_left zero_le_one).trans (a₂ n r).site.level_le) hε.le))
  rw [intervalIntegral.integral_add hh hh',intervalIntegral.integral_const,
    smul_eq_mul,mul_comm (t-s),intervalIntegral.integral_const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((intervalIntegral.integral_mono_interval hs.1 ht.1 ht.2
      (.of_forall fun r => (a₂ n r).nonneg) (hc 0 T)).trans (h.budget n)) hε.le)

include h W in
theorem Selection.modulus (p : Observable) (hL : 0 < L) (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ n, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, dist t s < δ →
      dist (track b γ f (a₂ n) p t) (track b γ f (a₂ n) p s) < ε := by
  obtain ⟨M,hM,hm⟩ := h.forward W p (show 0 < ε/2/L by positivity)
  let δ := ε/2/(M+1)
  have hd : 0 < δ := by unfold δ; positivity
  have hh (n) (s) (hs : s ∈ Icc (0:ℝ) T) (t) (ht : t ∈ Icc (0:ℝ) T)
      (hst : s ≤ t) (he : dist t s < δ) :
      dist (track b γ f (a₂ n) p t) (track b γ f (a₂ n) p s) < ε := by
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hst)] at he
    have hb := (lt_div_iff₀ (by positivity : 0 < M+1)).mp he
    rw [dist_eq_norm]
    refine (hm n s hs t ⟨hst,ht.2⟩).trans_lt ?_
    rw [div_mul_cancel₀ _ hL.ne']
    linarith
  refine ⟨δ,hd,fun n s hs t ht he => ?_⟩
  rcases le_total s t with hl|hl
  · exact hh n s hs t ht hl he
  rw [dist_comm] at he ⊢
  exact hh n t ht s hs hl he

end Transport
end FengWangKac.Boltzmann
