import FengWangKac.BoltzmannEntropySupportTime
import FengWangKac.BoltzmannEntropySupportBackground

/-! # A quantitative entropy and strong initial trace from the trajectory inequality -/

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

def initialEnergy (f : Velocity → ℝ) := 1 + ∫ v, ‖v‖^2*f v

theorem energy_estimate (hg : Density g) (hi : Integrable (fun v => ‖v‖^2*g v))
    (hs : SameMoments g f) : Expected volume (fun v => linearEnergy v*g v) (initialEnergy f) := by
  have he : (fun v => linearEnergy v*g v) = fun v => g v + ‖v‖^2*g v := by
    funext v
    rw [linearEnergy,add_mul,one_mul]
  rw [he]
  refine ⟨hg.integrable.add hi,?_⟩
  rw [integral_add hg.integrable hi,hg.mass,hs.energy]
  exact le_rfl

theorem depth_estimate (hf : Appendix.Datum f C a L) (h : Equation b γ f T a₄)
    (W : Dynamics b γ) (hJ : Admissible T a₄ J₀) :
    ∀ᵐ t ∂times T, scalar (depth C f) (a₄ t) - scalar (depth C f) f ≤
      tracePrice b T J₀ L (initialEnergy f) * t^tracePower γ := by
  have hs := h.conserves W (datum_density hf) (datum_energy hf)
  have hm : ∀ᵐ s ∂times T, Expected volume (fun v => linearEnergy v*a₄ s v) (initialEnergy f) := by
    filter_upwards [hJ.almost,hs] with s hh h'
    exact energy_estimate hh.density hh.energy_integrable h'
  filter_upwards [h.weak,hJ.almost,ae_restrict_mem measurableSet_Ioc] with t ht hh ht'
  apply le_of_tendsto ((depth_scalar hf hh.density hh.energy_integrable).sub
    (depth_scalar hf (datum_density hf) (datum_energy hf)))
  filter_upwards with n
  rw [ht (depthTest hf n),Transport.primitive,add_sub_cancel_left]
  exact time_estimate hf hJ W hm ht' n

theorem root_power (hK : 0 ≤ K) (ht : 0 ≤ t) :
    √(2*(K*t^αθ)) = √(2*K)*t^(αθ/2) := by
  rw [← mul_assoc,Real.sqrt_mul (by positivity : 0 ≤ 2*K),
    Real.sqrt_eq_rpow (t^αθ),← Real.rpow_mul ht]
  ring_nf

/-- A quantitative relative-entropy and strong initial trace outside one time-null set. -/
def StrongTrace (γ : ℝ) (f : Velocity → ℝ) (T : ℝ) (g : ℝ → Velocity → ℝ) :=
  ∃ K ≥ (0:ℝ), ∀ᵐ t ∂times T,
    Integrable (fun v => g t v*log (g t v/f v)) ∧
    velocityEntropy (g t) f ∈ Icc 0 (K*t^tracePower γ) ∧
    velocityL1 (g t) f ≤ √(2*K)*t^(tracePower γ/2)

theorem initial_trace (hf : Appendix.Datum f C a L) (h : Equation b γ f T a₄)
    (W : Dynamics b γ) (hG : ∀ᵐ t ∂times T, Gibbs f (a₄ t)) :
    StrongTrace γ f T a₄ := by
  obtain ⟨J,hJ⟩ := h.admissible
  have hK := tracePrice_nn b T J L (initialEnergy f)
  have hs := h.conserves W (datum_density hf) (datum_energy hf)
  refine ⟨_,hK,?_⟩
  filter_upwards [hs,hG,hJ.almost,depth_estimate hf h W hJ,ae_restrict_mem measurableSet_Ioc]
    with t hs hG ht hd ht'
  have he := (hG.relative hf ht.density ht.energy_integrable hs).trans hd
  refine ⟨he.integrable,⟨Viscosity.entropy_nonneg ht.density hf.density he.integrable,he.le⟩,?_⟩
  refine (density_pinsker ht.density hf.density he.integrable).trans ?_
  rw [← root_power hK ht'.1.le]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left he.le zero_le_two)

end EntropySupport
end FengWangKac.Boltzmann
