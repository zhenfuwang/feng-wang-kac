import FengWangKac.BoltzmannTransportDrift

/-! # A deterministic time-integrated Boltzmann equation on a common set of times -/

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

variable {σ : ℕ → ℕ} {p₁ : Observable}
variable {g₁ g₂ : ℝ → Velocity → ℝ} {v₀ w₀ x₀ : Velocity}
variable {R₀ I₀ M₀ L₀ D₀ K₀ c₁ A₀ Q r₀ s₀ : ℝ}

/-- A jointly measurable family of densities with integrable fourth moment
and Fisher bound. The integral identity holds for all bounded smooth
nonnegative Lipschitz tests at once on a common full-measure set of times. -/
structure Equation (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (T : ℝ)
    (g : ℝ → Velocity → ℝ) : Prop where
  admissible : ∃ J, Admissible T g J
  weak : ∀ᵐ t ∂times T, ∀ p : Observable, scalar p.ψ (g t) = primitive b γ f g p.ψ t

theorem Realization.equation (h : Realization b γ f P₁ T u K L a₂ a₄ J₀)
    (W : Dynamics b γ) (hf : Density f) (hT : 0 ≤ T) (hL : 0 < L)
    (hP : CompleteList P₁) : Equation b γ f T a₄ := by
  refine ⟨⟨J₀,h.limit⟩,?_⟩
  filter_upwards [h.limit.almost,h.observations W hT hL,ae_restrict_mem measurableSet_Ioc]
    with t ht hh ht'
  intro p
  obtain ⟨R,σ,hb,hs⟩ := hP p
  exact tendsto_nhds_unique ((scalar_limit ht.density p hb hs).congr (fun i => hh (σ i)))
    (h.limit.primitive_limit W hf hb hs ⟨ht'.1.le,ht'.2⟩)

theorem Equation.compact (h : Equation b γ f T a₄) (hf : Density f) :
    ∀ᵐ t ∂times T, ∀ ψ : Velocity → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
      scalar ψ (a₄ t) = primitive b γ f a₄ ψ t := by
  obtain ⟨J,hJ⟩ := h.admissible
  filter_upwards [hJ.almost,h.weak] with t ht hh
  intro ψ hψ hs
  obtain ⟨K,hk⟩ := test_bound hψ hs
  have h₁ := hh ⟨_,_,_,shifted_observable hk⟩
  change scalar (fun v => ψ v + K) (a₄ t) =
    primitive b γ f a₄ (fun v => ψ v + K) t at h₁
  rw [shifted_scalar hk ht.density,primitive,shifted_scalar hk hf] at h₁
  have he (r : ℝ) : flow (full b γ) (a₄ r) (fun v => ψ v + K) =
      flow (full b γ) (a₄ r) ψ := by simp only [flow,impact,add_sub_add_right_eq_sub]
  simp only [he] at h₁
  unfold primitive
  linarith

theorem separated (B : Mixture b γ f I U) (hf : Density f) (hT : 0 ≤ T)
    (hM : Budget U T M) (p : Observable) (hh : 0 < terminalGap B T p u) :
    ∃ g, Equation b γ f T g ∧ primitive b γ f g p.ψ T ≠ u := by
  have hh' : 0 < terminalGap B T (ensemble p 0) u := by simpa [ensemble] using hh
  obtain ⟨K,L,a,hK,hL,h⟩ := select B hT hM (ensemble p) hh'
  obtain ⟨a',h',g,J,hg,hs⟩ := h.admissible (dynamics B) hT hL (ensemble_complete p)
  have hr : Realization b γ f (ensemble p) T u K L a' g J := ⟨h',hg,hs⟩
  refine ⟨g,hr.equation (dynamics B) hf hT hL (ensemble_complete p),?_⟩
  have he := hK.trans_le (hr.terminal (dynamics B) hT hL)
  rw [abs_pos,sub_ne_zero] at he
  simpa [ensemble] using he

end Transport
end FengWangKac.Boltzmann
