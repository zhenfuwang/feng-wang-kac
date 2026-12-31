import FengWangKac.BoltzmannRenewalVersions

/-! # Every approximation sequence must develop arbitrarily high peaks near a loss of chaos -/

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

open Decay HigherOrder HigherOrder.Spacetime
open Continuation.Partial
open scoped ContDiff

/-- Interior regularity on just one bounded subsequence suffices. -/
theorem smooth_subsequence (hl : S.Limit σ u₀) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₀ < 1) (hs : 0 < s) (hn : ¬ Burst (S.path ∘ σ) s) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ MildGradient γ (version S (σ ∘ φ)) s := by
  obtain ⟨d,hd,M,_,φ,hφ,hm⟩ := not_burst hn
  let δ := min (s/2) (d/2)
  have hδ : 0 < δ := lt_min (half_pos hs) (half_pos hd)
  have hd' : δ < d := (min_le_right _ _).trans_lt (half_lt_self hd)
  have ha : 0 < s-δ := sub_pos.mpr ((min_le_left _ _).trans_lt (half_lt_self hs))
  have ht := lt_add_of_pos_right s hδ
  have hR : RegularFamily (Icc s (s+δ)) (S.path ∘ (σ ∘ φ)) := by
    intro k j
    obtain ⟨K,hK,hk⟩ := interior_bounds S hb hν ha (sub_lt_self _ hδ) ht.le M k j
    refine ⟨K,hK.le,fun n => hk (σ (φ n)) ?_⟩
    intro r hr v
    apply hm n r _ v
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith only [hr.1,hd'],by linarith only [hr.2,hd']⟩
  refine ⟨φ,hφ,mild_of_decay ht S.soft ?_⟩
  exact hR.uniform (hR.values (fun _ hr => hs.le.trans hr.1) (refine_limit hl hφ))

theorem no_mild_gradient (hl : S.Limit σ u₀) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hs : 0 ≤ s) (hp : CompactChaos.Point (particles hf.slice hb.folded hγ) u₀ s)
    (hh : ∀ ε > (0:ℝ), ∃ T ∈ Ioo 0 ε,
      ¬ Factors (particles hf.slice hb.folded hγ) u₀ (s+T)) :
    ¬ MildGradient γ (version S σ) s := by
  intro hm
  obtain ⟨t,ht,hc⟩ := (hm.turns (firstMoment hb hν) hγ).control (version_limit hl) S.below hs
  exact no_comparison hl hf hb hν hγ hg hd hs hp hh t ht hc

theorem burst_at_loss (hl : S.Limit σ u₀) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hs : 0 ≤ s) (hp : CompactChaos.Point (particles hf.slice hb.folded hγ) u₀ s)
    (hh : ∀ ε > (0:ℝ), ∃ T ∈ Ioo 0 ε,
      ¬ Factors (particles hf.slice hb.folded hγ) u₀ (s+T)) (hs' : 0 < s) :
    Burst (S.path ∘ σ) s := by
  by_contra hn
  obtain ⟨φ,hφ,he⟩ := smooth_subsequence hl hb hν hs' hn
  exact no_mild_gradient (refine_limit hl hφ) hf hb hν hγ hg hd hs hp hh he

end Renewal
end FengWangKac.Boltzmann
