import FengWangKac.BoltzmannEntropySupportClosed

/-! # An entropy-controlled trajectory witnessing any failure of factorization -/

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

theorem legal_separated (B : Mixture b γ f I U) (hB : Supported B) (hf : Density f) (hT : 0 ≤ T)
    (hM : Budget U T M) (p : Observable) (hh : 0 < terminalGap B T p u) :
    ∃ g, Equation b γ f T g ∧ (∀ᵐ t ∂times T, Gibbs f (g t)) ∧
      Transport.primitive b γ f g p.ψ T ≠ u := by
  have hh' : 0 < terminalGap B T (ensemble p 0) u := by simpa [ensemble] using hh
  obtain ⟨K,L,a,hK,hL,h,hg⟩ := select_legal B hB hT hM (ensemble p) hh'
  obtain ⟨a',g,J,hr,hg'⟩ := legal_admissible h hg (dynamics B) hT hL (ensemble_complete p)
  refine ⟨g,hr.equation (dynamics B) hf hT hL (ensemble_complete p),hg',?_⟩
  have he := hK.trans_le (hr.terminal (dynamics B) hT hL)
  rw [abs_pos,sub_ne_zero] at he
  simpa [ensemble] using he

theorem legal_witness (B : Mixture b γ f I U) (hB : Supported B) (hf : Density f) (hl : S.Limit φ u₀)
    (ht : 0 < T) (hm : Budget U T M)
    (hd : ¬ U k T =ᵐ[volume] tensorDensity (u₀ T)) :
    ∃ g, Equation b γ f T g ∧ (∀ᵐ t ∂times T, Gibbs f (g t)) ∧
      ¬ (∀ᵐ t ∂times T, g t =ᵐ[volume] u₀ t) := by
  have h : ¬ ∀ p : Observable, terminalGap B T p (scalar p.ψ (u₀ T)) ≤ 0 :=
    fun hh => hd (mixture_factor B hl ht.le hh k)
  push_neg at h
  obtain ⟨p,hp⟩ := h
  obtain ⟨g,hg,hG,hs⟩ := legal_separated B hB hf ht.le hm p hp
  exact ⟨g,hg,hG,fun he => hs (identified hg (dynamics B) hl p ht he)⟩

theorem from_particles (hl : S.Limit σ u₀) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1)
    (hγ : VerySoft γ) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (h : Marginal.Limit (particles hf.slice hb.folded hγ) φ U)
    (ht : 0 < T) (he : ¬ U k T =ᵐ[volume] tensorDensity (u₀ T)) :
    ∃ g, Equation b γ f T g ∧ (∀ᵐ t ∂times T, Gibbs f (g t)) ∧
      ¬ (∀ᵐ t ∂times T, g t =ᵐ[volume] u₀ t) := by
  have hz := chain hf.slice hb hν hγ hg hd
  obtain ⟨B⟩ := build_mixture (h.hierarchy hz) (first_of_power hb hν) S.soft S.base
    (fun _ hc => hc.deFinetti)
  exact legal_witness B (supported hf.slice hb hν hγ hg hd h B)
    ⟨hf.slice.continuous.measurable,fun v => (hf.slice.density.pos v).le,
      hf.slice.density.integrable,hf.slice.density.mass⟩ hl ht
    (budget_of_limit h hz (Marginal.fourth_int hf.slice.density hf.slice.bounds) T) he

end EntropySupport
end FengWangKac.Boltzmann
