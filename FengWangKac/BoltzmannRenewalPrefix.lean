import FengWangKac.BoltzmannRenewalEndpoint

/-! # The set of entropy-chaotic times is closed under increasing prefixes -/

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

def Factors (Z : ∀ n, ℝ → State n) (u : ℝ → Velocity → ℝ) (s : ℝ) :=
  ∀ φ U, Marginal.Limit Z φ U → U 2 s =ᵐ[volume] tensorDensity (u s)

theorem point_factors (hl : S.Limit σ u₀) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hs : 0 ≤ s) (hp : CompactChaos.Point (particles hf.slice hb.folded hγ) u₀ s) :
    Factors (particles hf.slice hb.folded hγ) u₀ s := by
  intro φ U hu
  have hz := chain hf.slice hb hν hγ hg hd
  exact (hu.tensor_of_point hz hs (version_density hl hs)
    ((CompactChaos.point_ae hl hs).mp hp)
    (fun _ hn => CompactChaos.finite hl hf hb.folded hγ hn hs) 2).trans
      (tensor_ae (version_eq hl hs) _)

theorem point_of_factors (hl : S.Limit σ u₀) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (ht : 0 ≤ t) (he : ∀ s ∈ Icc 0 t, Factors (particles hf.slice hb.folded hγ) u₀ s) :
    CompactChaos.Point (particles hf.slice hb.folded hγ) u₀ t := by
  have hz := chain hf.slice hb hν hγ hg hd
  have hh (s) (hs : s ∈ Icc 0 t) :
      PairLimit.PairConvergence (particles hf.slice hb.folded hγ) (version S σ) s := by
    refine hz.pair (datum_energy hf) hs.1 (version_density hl hs.1).mass ?_
    intro φ U hu
    exact (he s hs φ U hu).trans (tensor_ae (version_eq hl hs.1).symm _)
  refine (CompactChaos.point_ae hl ht).mpr
    (PairLimit.at_time_on hl hf hb.folded hγ ?_ ht (hh t (right_mem_Icc.mpr ht)))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact hh s ⟨hs.1.le,hs.2⟩

theorem prefix_closed (hl : S.Limit σ u₀) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (ht : 0 ≤ t) (he : ∀ s ∈ Ico 0 t, CompactChaos.Point (particles hf.slice hb.folded hγ) u₀ s) :
    CompactChaos.Point (particles hf.slice hb.folded hγ) u₀ t := by
  rcases ht.eq_or_lt with h|h
  · rw [← h]
    exact PairLimit.initial_point hl hf.slice hb.folded hγ
  have hh (s) (hs : s ∈ Ico 0 t) :=
    point_factors hl hf hb hν hγ hg hd hs.1 (he s hs)
  refine point_of_factors hl hf hb hν hγ hg hd ht (fun s hs => ?_)
  rcases hs.2.eq_or_lt with hs'|hs'
  · subst s
    intro φ U hu
    have hz := chain hf.slice hb hν hγ hg hd
    have h₁ := first_of_power hb hν
    exact endpoint (hu.hierarchy hz) (tensor_hierarchy hl h₁) h₁ hγ h
      (fun r hr => hh r hr φ U hu)
  exact hh s ⟨hs.1,hs'⟩

end Renewal
end FengWangKac.Boltzmann
