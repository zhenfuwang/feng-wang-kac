import FengWangKac.BoltzmannEntropySupportTrace

/-! # Uniform entropic chaos from uniqueness with the quantitative strong trace -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace EntropySupport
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

/-- Every failure of factorization admits a witness in this class. The entropy
bound is relative to the initial value, without assuming a two-time inequality. -/
structure Trajectory (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (T : ℝ)
    (g : ℝ → Velocity → ℝ) : Prop where
  equation : Equation b γ f T g
  conserved : ∀ᵐ t ∂times T, SameMoments (g t) f
  moments : AllMoments T g
  entropy : ∀ᵐ t ∂times T,
    Integrable (fun v => g t v * log (g t v / thermal 1 0 v)) ∧
    velocityEntropy (g t) (thermal 1 0) ≤ velocityEntropy f (thermal 1 0)
  trace : StrongTrace γ f T g

theorem trajectory (h : Equation b γ f T a₄) (hf : Appendix.Datum f C a L)
    (W : Dynamics b γ) (hG : ∀ᵐ t ∂times T, Gibbs f (a₄ t)) :
    Trajectory b γ f T a₄ := by
  refine ⟨h,h.conserves W (datum_density hf) (datum_energy hf),h.moments W hf,?_,
    initial_trace hf h W hG⟩
  obtain ⟨J,hJ⟩ := h.admissible
  filter_upwards [hG,hJ.almost] with t hg ht
  have he := hg.entropy ht.density
  exact ⟨he.integrable,he.le⟩

def EntropyUniqueness (b : Angular) (γ : ℝ) (f : Velocity → ℝ)
    (u : ℝ → Velocity → ℝ) :=
  ∀ T > 0, ∀ g, Trajectory b γ f T g → ∀ᵐ t ∂times T, g t =ᵐ[volume] u t

theorem EntropyUniqueness.tensor (hu : EntropyUniqueness b γ f u₀) (hl : S.Limit σ u₀)
    (hf : Appendix.Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₀ < 1) (hγ : VerySoft γ) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (h : Marginal.Limit (particles hf.slice hb.folded hγ) φ U)
    (ht : 0 < T) (k : ℕ) :
    U k T =ᵐ[volume] tensorDensity (u₀ T) := by
  by_contra he
  obtain ⟨g,hg',hG,hd'⟩ := from_particles hl hf hb hν hγ hg hd h ht he
  have W : Dynamics b γ := ⟨first_of_power hb hν,hγ,firstMoment hb hν⟩
  exact hd' (hu T ht g (trajectory hg' hf W hG))

theorem EntropyUniqueness.chaos (hu : EntropyUniqueness b γ f u₀) (hl : S.Limit σ u₀)
    (hf : Appendix.Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₀ < 1) (hγ : VerySoft γ) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) : UniformChaos (particles hf.slice hb.folded hγ) u₀ := by
  apply (iff_factorization hl hf hb hν hγ hg hd).mpr
  intro φ U h
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact hu.tensor hl hf hb hν hγ hg hd h (mem_Ioi.mp ht) 2

end EntropySupport
end FengWangKac.Boltzmann
