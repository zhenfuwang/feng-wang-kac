import FengWangKac.BoltzmannEntropySupportHalfline

/-! # A common Gibbs inequality for the components of any subsequential hierarchy -/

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

theorem one_probe (hu : Marginal.Limit Z φ U) (hz : Chain b γ f I Z)
    (ht : 0 ≤ t) (Λ₁ : DeFinetti (fun k => U k t) J) (p : Observable)
    (he : ∀ δ > 0, ∀ n, 2 ≤ n → (∫ V in high f p δ n, Z n t V) ≤ remainder f δ n) :
    ∀ᵐ ω ∂Λ₁.μ, scalar p.ψ (Λ₁.f ω) ≤ threshold f p := by
  refine scalar_support (scalar_measurable Λ₁ p.regular.meas)
    (fun ω => (p.regular.scalar_range (Λ₁.density ω)).1)
    (fun n => p.regular.average_int Λ₁ (continuous_id.pow n)) ?_
  intro k
  have hh := sharp_step hu hz ht p k he
  rw [← p.regular.average_monomial Λ₁ (k+1) (hu.integrable _ _ ht),
    ← p.regular.average_monomial Λ₁ k (hu.integrable _ _ ht)] at hh
  exact hh

theorem threshold_limit (f : Velocity → ℝ) (p : Observable)
    (hb : ∀ n, (P₁ (σ n)).K = R ∧ (P₁ (σ n)).M = R)
    (ht : ∀ v, Tendsto (fun n => (P₁ (σ n)).ψ v) atTop (𝓝 (p.ψ v))) :
    Tendsto (fun n => threshold f (P₁ (σ n))) atTop (𝓝 (threshold f p)) := by
  have hl : Tendsto (fun n => normalization (P₁ (σ n))) atTop (𝓝 (normalization p)) := by
    refine tendsto_integral_of_dominated_convergence (fun v => reference v * exp R)
      (fun n => (tilt_int (P₁ (σ n))).aestronglyMeasurable)
      (reference_density.integrable.mul_const _) (fun n => ?_) ?_
    · filter_upwards with v
      have hp := reference_density.pos v
      rw [expWeight,one_mul,Real.norm_of_nonneg (mul_pos hp (exp_pos _)).le]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (((P₁ (σ n)).regular.range _).2.trans_eq (hb n).2)) hp.le
    filter_upwards with v
    exact (((ht v).const_mul 1).rexp).const_mul _
  exact (hl.log (zero_lt_one.trans_le (normalization_ge p)).ne').const_add _

/-- The variational Gibbs inequality against the unit-temperature Maxwellian. -/
def Gibbs (f g : Velocity → ℝ) : Prop :=
  ∀ p : Observable, scalar p.ψ g ≤ threshold f p

theorem gibbs_of_list (hP : CompleteList P₁) (hh : Density g)
    (hx : ∀ n, scalar (P₁ n).ψ g ≤ threshold f (P₁ n)) : Gibbs f g := by
  intro p
  obtain ⟨R,σ,hb,ht⟩ := hP p
  exact le_of_tendsto_of_tendsto' (scalar_limit hh p hb ht)
    (threshold_limit f p hb ht) (fun n => hx (σ n))

theorem support (hf : LogSlice f c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hu : Marginal.Limit (particles hf hb.folded hγ) φ U)
    (ht : 0 ≤ t) (Λ₁ : DeFinetti (fun k => U k t) J) :
    ∀ᵐ ω ∂Λ₁.μ, Gibbs f (Λ₁.f ω) := by
  let P := ensemble (energyTest 0 0)
  have hz := chain hf hb hν hγ hg hd
  have h (i : ℕ) := one_probe hu hz ht Λ₁ (P i) (fun _ hδ _ hn =>
    deviation hf hb.folded hγ hn ht hδ _)
  filter_upwards [ae_all_iff.mpr h] with ω hω
  exact gibbs_of_list (ensemble_complete _) (Λ₁.density ω) hω

end EntropySupport
end FengWangKac.Boltzmann
