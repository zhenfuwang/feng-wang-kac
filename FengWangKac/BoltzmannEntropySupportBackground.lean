import FengWangKac.BoltzmannEntropySupportDepthTest

/-! # Change of reference and Pinsker for densities allowed to vanish -/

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

theorem density_pinsker {f M : Velocity → ℝ}
    (hf : Density f) (hM : PositiveDensity M)
    (hi : Integrable (fun v => f v * log (f v / M v))) :
    velocityL1 f M ≤ √(2 * velocityEntropy f M) := by
  have hpair : EntropyPair (N := 1) (tensorDensity f) (tensorDensity M) := by
    refine ⟨ae_of_all _ fun V => tensorDensity_nonneg hf.nonneg V,
      ae_of_all _ (tensorDensity_pos hM.pos), tensorDensity_mass_one hf.mass,
      tensorDensity_mass_one hM.mass, ?_⟩
    refine (tensorDensity_integrable (N := 1) hi).congr (ae_of_all _ ?_)
    intro V
    simp [entropyDensity, tensorDensity]
  have heq (φ : Velocity → ℝ) : (∫ V : Configuration 1, φ (V 0)) = ∫ v, φ v := by
    simpa [tensorDensity] using integral_tensorDensity (N := 1) φ
  unfold velocityL1 velocityEntropy
  rw [← heq (fun v => |f v - M v|), ← heq (fun v => f v * log (f v / M v))]
  simpa [normalizedEntropy, entropyDensity, tensorDensity] using hpair.pinsker zero_lt_one

def background (C : ℝ) (v : Velocity) := log (reference v) - log C

theorem background_eq (C : ℝ) (v : Velocity) :
    background C v = log (thermalScale 1) - log C - (1/2)*‖v‖^2 := by
  unfold background reference thermal bell
  rw [sub_zero,log_mul (thermalScale_pos zero_lt_one).ne' (exp_pos _).ne',log_exp]
  ring

theorem background_formula (C : ℝ) (hg : Density g)
    (hi : Integrable (fun v => ‖v‖^2*g v)) :
    Integrable (fun v => background C v*g v) ∧
      scalar (background C) g =
        (log (thermalScale 1) - log C) * (∫ v, g v) - (1/2) * (∫ v, ‖v‖^2*g v) := by
  have he : (fun v => background C v*g v) = fun v =>
      (log (thermalScale 1)-log C)*g v - (1/2)*(‖v‖^2*g v) := by
    funext v
    rw [background_eq,sub_mul,mul_assoc]
  unfold scalar
  rw [he]
  refine ⟨(hg.integrable.const_mul _).sub (hi.const_mul _),?_⟩
  rw [integral_sub (hg.integrable.const_mul _) (hi.const_mul _),integral_const_mul,
    integral_const_mul]

theorem entropy_identity (hf : Appendix.Datum f C a L) (hg : Density g)
    (hi : Integrable (fun v => ‖v‖^2*g v))
    (he : Integrable (fun v => g v*log (g v/reference v))) :
    Integrable (fun v => g v*log (g v/f v)) ∧
      velocityEntropy g f = velocityEntropy g reference + scalar (depth C f) g +
        scalar (background C) g := by
  have hx : (fun v => g v*log (g v/f v)) = fun v =>
      g v*log (g v/reference v) + depth C f v*g v + background C v*g v := by
    funext v
    by_cases hv : g v = 0
    · simp [hv]
    rw [log_div hv (hf.density.pos _).ne',log_div hv (reference_density.pos _).ne']
    unfold depth logDensity background
    ring
  have hd := depth_integrable hf hg hi
  have hb := (background_formula C hg hi).1
  unfold velocityEntropy scalar
  rw [hx]
  refine ⟨(he.add hd).add hb,?_⟩
  have hi' : Integrable (fun v => g v*log (g v/reference v) + depth C f v*g v) := he.add hd
  rw [integral_add hi' hb,integral_add he hd]

theorem datum_density (hf : Appendix.Datum f C a L) : Density f :=
  ⟨hf.smooth.continuous.measurable,fun v => (hf.density.pos v).le,
    hf.density.integrable,hf.density.mass⟩

theorem datum_energy (hf : Appendix.Datum f C a L) : Integrable (fun v => ‖v‖^2*f v) :=
  LongTime.energy_int hf.density hf.slice.bounds

theorem Gibbs.relative (h : Gibbs f g) (hf : Appendix.Datum f C a L) (hg : Density g)
    (hi : Integrable (fun v => ‖v‖^2*g v)) (hs : SameMoments g f) :
    Expected volume (fun v => g v*log (g v/f v))
      (scalar (depth C f) g - scalar (depth C f) f) := by
  obtain ⟨_,_,_,_,hr⟩ := thermal_stationary zero_lt_one 0
  have hh := h.entropy hg
  have he : velocityEntropy g reference ≤ velocityEntropy f reference := hh.le
  have hb : scalar (background C) g = scalar (background C) f := by
    rw [(background_formula C hg hi).2,(background_formula C (datum_density hf)
      (datum_energy hf)).2,hs.mass,hs.energy]
  obtain ⟨hi',hg'⟩ := entropy_identity hf hg hi hh.integrable
  have hf' := (entropy_identity hf (datum_density hf) (datum_energy hf)
    (LongTime.entropy_int hf.density hf.slice.bounds hr.density hr.bounds)).2
  have hz : velocityEntropy f f = 0 := by
    simp [velocityEntropy,div_self (hf.density.pos _).ne']
  refine ⟨hi',?_⟩
  change velocityEntropy g f ≤ _
  linarith only [hf',hg',he,hb,hz]

end EntropySupport
end FengWangKac.Boltzmann
