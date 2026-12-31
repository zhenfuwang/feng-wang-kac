import FengWangKac.BoltzmannRenewalStrong

/-! # Transferring entropy control to a Gaussian lower envelope using collision invariants -/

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

def logFloor (d D : ℝ) (f : Velocity → ℝ) (v : Velocity) := log (f v / bell d D v)

theorem floor_nn (hl : LongTime.Floor f d D) (v : Velocity) : 0 ≤ logFloor d D f v :=
  log_nonneg ((le_div_iff₀ (mul_pos hl.amplitude (exp_pos _))).mpr
    ((one_mul _).le.trans (hl.lower v)))

theorem floor_meas (hf : Density f) (d D : ℝ) : Measurable (logFloor d D f) :=
  (hf.measurable.div (by unfold bell; fun_prop)).log

theorem floor_formula (hd : 0 < d) (D : ℝ) (hg : Density g)
    (hi : Integrable (fun v => ‖v‖^2*g v))
    (he : Integrable (fun v => g v*log (g v/EntropySupport.reference v))) :
    Integrable (fun v => logFloor d D g v * g v) ∧
      scalar (logFloor d D g) g =
        EntropySupport.initialCost g + scalar (background d) g + D*(∫ v, ‖v‖^2*g v) := by
  have hj := (background_formula d hg hi).1
  have hk : Integrable (fun v => g v*log (g v/EntropySupport.reference v)
      + background d v*g v) := he.add hj
  have hx : (fun v => logFloor d D g v * g v) = fun v =>
      g v*log (g v/EntropySupport.reference v) + background d v*g v + D*(‖v‖^2*g v) := by
    funext v
    by_cases hv : g v = 0
    · simp [hv]
    rw [logFloor,log_div hv (show 0 < bell d D v from mul_pos hd (exp_pos _)).ne',bell,log_mul hd.ne' (exp_pos _).ne',
      log_exp,log_div hv (reference_density.pos _).ne',background]
    ring
  unfold scalar EntropySupport.initialCost
  rw [hx]
  refine ⟨hk.add (hi.const_mul _),?_⟩
  rw [integral_add hk (hi.const_mul _),integral_add he hj,integral_const_mul]

theorem floor_compare (hd : 0 < d) (D : ℝ) (hf : Density f) (hg : Density g)
    (hi : Integrable (fun v => ‖v‖^2*f v)) (hj : Integrable (fun v => ‖v‖^2*g v))
    (he : Integrable (fun v => f v*log (f v/EntropySupport.reference v)))
    (h : Gibbs f g) (hs : SameMoments g f) :
    Expected volume (fun v => logFloor d D g v*g v) (scalar (logFloor d D f) f) := by
  have hh := h.entropy hg
  obtain ⟨hk,hg'⟩ := floor_formula hd D hg hj hh.integrable
  refine ⟨hk,?_⟩
  change scalar (logFloor d D g) g ≤ _
  rw [hg',(floor_formula hd D hf hi he).2,(background_formula d hg hj).2,
    (background_formula d hf hi).2,hs.mass,hs.energy]
  exact add_le_add (add_le_add hh.le le_rfl) le_rfl

end Renewal
end FengWangKac.Boltzmann
