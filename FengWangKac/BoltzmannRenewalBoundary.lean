import FengWangKac.BoltzmannRenewalTrajectory

/-! # A first possible loss of factorization lies strictly after time zero -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Renewal
open EntropySupport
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
variable {q N x y z ξ₁ : ℝ}
variable {v₃ : ℝ → Velocity → ℝ}
open Continuation.Partial.Smoothing

theorem classical_point (hl : S.Limit σ u₀) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hs : Continuation.Partial.Solvable b γ f s) :
    CompactChaos.Point (particles hf.slice hb.folded hγ) u₀ s := by
  obtain ⟨K,_,he⟩ := Terminal.finite_before hl hf.slice hb hγ hs
  obtain ⟨q,_,_,_,_,_,_,hq⟩ := hs
  have hz := right_mem_Icc.mpr hq.time
  refine (CompactChaos.point_ae hl hq.time).mpr ?_
  unfold CompactChaos.Point
  refine squeeze_zero' ?_ ?_ (log_vanish K)
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact ((he n hn).finite s hz).entropy_nonneg
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (he n hn).pointwise s hz

theorem first_loss (hl : S.Limit σ u₀) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hn : ¬ UniformChaos (particles hf.slice hb.folded hγ) u₀) :
    let Z := particles hf.slice hb.folded hγ
    ∃ s > (0:ℝ), (∀ r ∈ Icc 0 s, CompactChaos.Point Z u₀ r) ∧
      ∀ ε > (0:ℝ), ∃ T ∈ Ioo 0 ε, ¬ Factors Z u₀ (s+T) := by
  intro Z
  let E := {t : ℝ | 0 ≤ t ∧ ¬ Factors Z u₀ t}
  have hn' : E.Nonempty := by
    by_contra he
    apply hn
    apply (CompactChaos.iff_ae hl hf hb hγ).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    apply point_of_factors hl hf hb hν hγ hg hd (mem_Ioi.mp ht).le
    exact fun r hr => by_contra (fun h => he ⟨r,hr.1,h⟩)
  obtain ⟨τ,hτ,q,c,K,r,B,hi,hq,_⟩ := hl.strong_initial hf hb one_pos
  have h₀ : τ ∈ lowerBounds E := by
    intro t ht
    by_contra! hh
    exact ht.2 (point_factors hl hf hb hν hγ hg hd ht.1
      (classical_point hl hf hb hγ ⟨q,c,K,r,L+1,B,hi,restrict_solution hq ⟨ht.1,hh.le⟩⟩))
  let s := sInf E
  have hs : 0 < s := hτ.1.trans_le (le_csInf hn' h₀)
  have he (t) (ht : t ∈ Ico (0:ℝ) s) : Factors Z u₀ t := by
    by_contra hh
    exact ht.2.not_ge (csInf_le ⟨τ,h₀⟩ (show t ∈ E from ⟨ht.1,hh⟩))
  have hp (t) (ht : t ∈ Ico (0:ℝ) s) : CompactChaos.Point Z u₀ t :=
    point_of_factors hl hf hb hν hγ hg hd ht.1
      (fun r hr => he r ⟨hr.1,hr.2.trans_lt ht.2⟩)
  have hu := prefix_closed hl hf hb hν hγ hg hd hs.le hp
  refine ⟨s,hs,fun t ht => ?_,fun ε hε => ?_⟩
  · rcases ht.2.eq_or_lt with h|h
    · rwa [h]
    exact hp t ⟨ht.1,h⟩
  obtain ⟨t,ht,hh⟩ := exists_lt_of_csInf_lt hn' (show sInf E < s+ε from lt_add_of_pos_right _ hε)
  have hst : s < t := lt_of_le_of_ne (csInf_le ⟨τ,h₀⟩ ht) fun h =>
    ht.2 (h ▸ point_factors hl hf hb hν hγ hg hd hs.le hu)
  refine ⟨t-s,⟨sub_pos.mpr hst,by linarith only [hh]⟩,?_⟩
  rw [add_sub_cancel]
  exact ht.2

end Renewal
end FengWangKac.Boltzmann
