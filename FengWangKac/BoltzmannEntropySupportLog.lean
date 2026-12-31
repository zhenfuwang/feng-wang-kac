import FengWangKac.BoltzmannEntropySupportProbe

/-! # Pass from smooth probes to the logarithm of a regularized density ratio -/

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

theorem tilt_formula (hd : 0 < δ) (hg : Density g)
    (he : p₁.ψ = logarithm δ (cropped g n)) :
    normalization p₁ ≤ 1 + δ⁻¹ := by
  have hh : expWeight reference p₁.ψ 1 =
      fun v => reference v + δ⁻¹ * cropped g n v := by
    funext v
    have hp := reference_density.pos v
    have ha := zero_lt_one.trans_le (log_argument hd (cropped_nn hg n v))
    rw [he,expWeight,one_mul,logarithm,exp_log ha]
    field_simp
  have hi := (cropped_mass hg n).scale (inv_pos.mpr hd).le
  rw [normalization,hh,integral_add reference_density.integrable hi.integrable,reference_density.mass]
  exact add_le_add le_rfl (hi.le.trans (mul_one _).le)

/-- The upper bound in the entropy variational formula with a free constant. -/
def Variational (D : ℝ) (g : Velocity → ℝ) :=
  ∀ p : Observable, scalar p.ψ g ≤ D + log (normalization p)

theorem Variational.log_bound (h : Variational D g) (hd : 0 < δ) (hg : Density g) (n : ℕ) :
    Expected volume (fun v => logarithm δ (cropped g n) v*g v)
      (D + log (1+δ⁻¹)) := by
  obtain ⟨p,he⟩ := logarithm_probe hd hg n
  rw [← he]
  exact ⟨p.int hg,(h p).trans (add_le_add le_rfl (Real.log_le_log
    (zero_lt_one.trans_le (normalization_ge p)) (tilt_formula hd hg he)))⟩

theorem Variational.smoothed (h : Variational D g) (hg : Density g) (hd : 0 < δ) :
    Expected volume (fun v => logarithm δ g v*g v) (D + log (1+δ⁻¹)) := by
  refine expected_limit (fun n => h.log_bound hd hg n)
    (fun n v => mul_nonneg (Real.log_nonneg (log_argument hd (cropped_nn hg n v))) (hg.nonneg v))
    ?_
  filter_upwards [cropped_limit hg] with v hv
  exact (((hv.div_const (δ*reference v)).const_add 1).log
    (zero_lt_one.trans_le (log_argument hd (hg.nonneg v))).ne').mul_const _

theorem Gibbs.variational (h : Gibbs f g) : Variational (initialCost f) g := h

theorem Gibbs.log_bound (h : Gibbs f g) (hd : 0 < δ) (hg : Density g) (n : ℕ) :
    Expected volume (fun v => logarithm δ (cropped g n) v*g v)
      (initialCost f + log (1+δ⁻¹)) :=
  h.variational.log_bound hd hg n

theorem Gibbs.smoothed (h : Gibbs f g) (hg : Density g) (hd : 0 < δ) :
    Expected volume (fun v => logarithm δ g v*g v) (initialCost f + log (1+δ⁻¹)) :=
  h.variational.smoothed hg hd

end EntropySupport
end FengWangKac.Boltzmann
