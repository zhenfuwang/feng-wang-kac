import FengWangKac.BoltzmannRenewalLocation
import FengWangKac.BoltzmannTailRegularityRelaxation
import FengWangKac.BoltzmannWindowWeak

/-! # Pair convergence need only be checked immediately after potentially singular times -/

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

open Continuation.Partial PairLimit
variable {O : Set ℝ}

/-- The two-particle test is local on the right of the singular set. The
length of the interval in the test can depend on the initial time. -/
theorem iff_right_test (hl : S.Limit σ u₀) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) :
    UniformChaos (particles hf.slice hb.folded hγ) u₀ ↔
      ∀ s ∈ singular u₀, ∃ t > s, ∀ᵐ r ∂volume.restrict (Ioo s t),
        WeakPairConvergence (particles hf.slice hb.folded hγ) u₀ r := by
  constructor
  · intro h s hs
    exact ⟨s+1,lt_add_one _,ae_restrict_of_ae_restrict_of_subset
      (fun _ hr => hs.1.trans hr.1) ((PairLimit.iff_weak_pair hl hf hb hγ).mp h)⟩
  intro h
  by_contra hn
  obtain ⟨s,hs,hp,hh,_⟩ := simultaneous hl hf hb hν hγ hg hd hn
  have hs' : s ∈ singular u₀ := by
    refine ⟨hs,fun h' => ?_⟩
    obtain ⟨t,ht,he⟩ := Spatial.local_control hl hb hν hs h'
    obtain ⟨T,hT,hf'⟩ := hh (t-s) (sub_pos.mpr ht)
    exact hf' (factors_after hl hf hb hν hγ hg hd hs.le (hp _ (right_mem_Icc.mpr hs.le))
      (le_add_of_nonneg_right hT.1.le)
      (he.restrict (Ioc_subset_Ioc_right (by linarith only [hT.2] : s+T ≤ t))))
  obtain ⟨t,ht,ht'⟩ := h s hs'
  have hi := (CompactChaos.Window.iff_weak_pair hl hf hb.folded hγ hs ht
    (hp s (right_mem_Icc.mpr hs.le))).mpr ht'
  obtain ⟨T,hT,hf'⟩ := hh (t-s) (sub_pos.mpr ht)
  have hv : s+T ∈ Icc s t := ⟨by linarith [hT.1],by linarith [hT.2]⟩
  exact hf' (point_factors hl hf hb hν hγ hg hd (hs.le.trans hv.1) (hi.point hv))

theorem iff_neighborhood (hl : S.Limit σ u₀) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (ho : IsOpen O) (hp : O ⊆ Ioi 0) (he : singular u₀ ⊆ O) :
    UniformChaos (particles hf.slice hb.folded hγ) u₀ ↔
      ∀ᵐ r ∂volume.restrict O, WeakPairConvergence (particles hf.slice hb.folded hγ) u₀ r := by
  refine ⟨fun h => ae_restrict_of_ae_restrict_of_subset hp
    ((PairLimit.iff_weak_pair hl hf hb hγ).mp h),fun h =>
      (iff_right_test hl hf hb hν hγ hg hd).mpr ?_⟩
  intro s hs
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (he hs))
  refine ⟨s+r,lt_add_of_pos_right _ hr,ae_restrict_of_ae_restrict_of_subset ?_ h⟩
  intro t ht
  apply hh
  rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr ht.1)]
  linarith only [ht.2]

end Renewal
end FengWangKac.Boltzmann
