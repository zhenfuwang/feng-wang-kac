import FengWangKac.BoltzmannRenewalSupport

/-! # Restarting the full marginal hierarchy at a time of factorization -/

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

def delayed (s : ℝ) (U : ∀ k, ℝ → Configuration k → ℝ) :=
  fun k t => U k (s+t)

theorem delay_hierarchy (hu : Hierarchy b γ f I U) (hs : 0 ≤ s)
    (hi : ∀ k, U k s =ᵐ[volume] tensorDensity g) :
    Hierarchy b γ g I (delayed s U) where
  law k t ht := hu.law k _ (add_nonneg hs ht)
  initial k := by simpa only [delayed,add_zero] using hi k
  consistent ι t ht := hu.consistent ι _ (add_nonneg hs ht)
  equation := by
    intro k a d L M P ha had hp hl hm
    obtain ⟨hh,he⟩ := hu.equation (k := k) (add_nonneg hs ha) (add_le_add_left had s)
      hp hl hm
    unfold delayed
    refine ⟨?_,?_⟩
    · simpa only [add_sub_cancel_left] using hh.comp_add_left s
    rw [intervalIntegral.integral_comp_add_left
      (fun r => external (full b γ) (U (k+1) r) P)]
    exact he

theorem delay_budget (hu : Budget U (s+T) M) (hs : 0 ≤ s) :
    Budget (delayed s U) T M :=
  fun t ht => hu _ ⟨add_nonneg hs ht.1,add_le_add_left ht.2 s⟩

theorem restarted (hl : S.Limit σ u₀) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hu : Marginal.Limit (particles hf.slice hb.folded hγ) φ U)
    (hs : 0 ≤ s) (hp : CompactChaos.Point (particles hf.slice hb.folded hγ) u₀ s)
    (T : ℝ) :
    ∃ I M, Budget (delayed s U) T M ∧
      ∃ B : Mixture b γ (version S σ s) I (delayed s U), Supported B := by
  have hz := chain hf.slice hb hν hγ hg hd
  have hi := hu.tensor_of_point hz hs (version_density hl hs)
    ((CompactChaos.point_ae hl hs).mp hp) (fun _ hn => CompactChaos.finite hl hf hb.folded hγ hn hs)
  have hh := delay_hierarchy (hu.hierarchy hz) hs hi
  obtain ⟨B⟩ := build_mixture hh (first_of_power hb hν) S.soft S.base
    (fun _ hc => hc.deFinetti)
  have hM := delay_budget (budget_of_limit hu hz
    (Marginal.fourth_int hf.slice.density hf.slice.bounds) (s+T)) hs
  exact ⟨_,_,hM,B,fun t _ => later_support hl hf hb hν hγ hg hd hu hs
    (le_add_of_nonneg_right (le_max_left 0 t)) hp (B.mix t)⟩

end Renewal
end FengWangKac.Boltzmann
