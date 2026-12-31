import FengWangKac.BoltzmannEntropySupportEntropy

/-! # Projection of mixtures supported on the initial entropy sublevel -/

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

def Supported (B : Mixture b γ f I U) :=
  ∀ t ≥ 0, ∀ᵐ ω ∂(B.mix t).μ, Gibbs f ((B.mix t).f ω)

theorem supported (hf : LogSlice f c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hu : Marginal.Limit (particles hf hb.folded hγ) φ U)
    (B : Mixture b γ f I U) : Supported B :=
  fun t _ => support hf hb hν hγ hg hd hu (le_max_left 0 t) (B.mix t)

abbrev Legal (f : Velocity → ℝ) := {a : Transport.Control // Gibbs f a.f}

def constrained (f : Velocity → ℝ) (W : Dynamics b γ) (P : Fin k → Observable) :
    Coordinates (Legal f) (Fin k → ℝ) where
  obs a := sample P a.val.f
  drift a := push b γ P a.val.f
  cost a := a.val.cost
  nonneg a := a.val.nonneg
  bound := ⟨_,Finset.sum_nonneg (fun i _ => (P i).nonneg),fun a =>
    sample_bound _ a.val.site.density⟩
  sublinear _ hε := by
    obtain ⟨M,hM,h⟩ := W.push_bound P hε
    exact ⟨M,hM,fun a => h a.val⟩

def cloud (B : Mixture b γ f I U) (hB : Supported B) (hM : Budget U T M) (P : Fin k → Observable) :
    Cloud (constrained f (dynamics B) P) Sample T (Transport.allowance I M) where
  μ t := (B.mix t).μ
  prob t := (B.mix t).prob
  Y t ω := sample P ((B.mix t).f ω)
  B t ω := push b γ P ((B.mix t).f ω)
  hm t _ := measurable_pi_lambda _ (fun i => scalar_measurable _ (P i).regular.meas)
  hb t _ := mixed_int (B.mix t) (dynamics B) P
  lift t ht := by
    have he : Expected volume (fun V => quartic V * U 1 (max 0 t) V) M := by
      rw [max_eq_right ht.1]
      exact hM t ht
    obtain ⟨c,hc,hh⟩ := lift_controls (B.mix t) he
    refine ⟨c,hc.integrable,hc.le,?_⟩
    filter_upwards [hh,hB t ht.1] with ω hω hG
    obtain ⟨a,ha,hh⟩ := hω
    rw [ha] at hG ⊢
    exact ⟨⟨a,hG⟩,rfl,rfl,hh⟩

theorem legal_exists (hB : Supported B) (hT : 0 ≤ T) (hM : Budget U T M) :
    Nonempty (Legal f) := by
  have he : Expected volume (fun V => quartic V * U 1 (max 0 0) V) M := by
    rw [max_self]
    exact hM 0 ⟨le_rfl,hT⟩
  obtain ⟨_,_,hh⟩ := lift_controls (B.mix 0) he
  obtain ⟨_,⟨a,ha,_⟩,hg⟩ := (hh.and (hB 0 le_rfl)).exists
  rw [ha] at hg
  exact ⟨⟨a,hg⟩⟩

theorem legal_steps {a : ℝ → Legal f} (ha : Steps a) : Steps (fun t => (a t).val) := by
  induction ha with
  | constant h => exact Steps.constant _
  | prepend u s h ih =>
    simp only [apply_ite Subtype.val]
    exact .prepend _ _ ih

end EntropySupport
end FengWangKac.Boltzmann
