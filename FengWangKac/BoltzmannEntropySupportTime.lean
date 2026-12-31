import FengWangKac.BoltzmannEntropySupportAngular

/-! # Integrating the scaled logarithmic drift up to a variable endpoint -/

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

def tracePower (γ : ℝ) := (γ+4)/2

theorem tracePower_pos (hγ : VerySoft γ) : 0 < tracePower γ := by
  unfold tracePower
  linarith [hγ.1]

theorem weight_identity (ht : 0 < t) (γ : ℝ) :
    weight γ (√t) * t = t^tracePower γ := by
  rw [weight,Real.sqrt_eq_rpow,← Real.rpow_mul ht.le,← Real.rpow_add_one ht.ne']
  congr 1
  unfold tracePower
  ring

def tracePrice (b : Angular) (T : ℝ) (J : ℝ → ℝ) (L M : ℝ) :=
  |driftPrice b L M| * (1 + ∫ s, ‖J s‖ ∂times T)

theorem tracePrice_nn (b : Angular) (T : ℝ) (J : ℝ → ℝ) (L M : ℝ) :
    0 ≤ tracePrice b T J L M :=
  mul_nonneg (abs_nonneg _) (add_nonneg zero_le_one (integral_nonneg (fun _ => norm_nonneg _)))

theorem time_estimate (hf : Appendix.Datum f C a L) (h : Admissible T a₄ J₀)
    (W : Dynamics b γ)
    (hm : ∀ᵐ s ∂times T, Expected volume (fun v => linearEnergy v*a₄ s v) M)
    (ht : t ∈ Ioc 0 T) (n : ℕ) :
    (∫ s in (0:ℝ)..t, flow (full b γ) (a₄ s) (depthTest hf n).ψ) ≤
      tracePrice b T J₀ L M * t^tracePower γ := by
  have hr := Real.sqrt_pos.mpr ht.1
  have hw := weight_nn hr γ
  let K := weight γ (√t) * |driftPrice b L M|
  have hk : 0 ≤ K := mul_nonneg hw (abs_nonneg _)
  have hle : volume.restrict (Ioc (0:ℝ) t) ≤ times T :=
    Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl
  have hi := h.total.norm.mono_measure hle
  have hj : Integrable (fun s => 1+t*‖J₀ s‖) (volume.restrict (Ioc 0 t)) :=
    (integrable_const _).add (hi.const_mul _)
  rw [intervalIntegral.integral_of_le ht.1.le]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hj.const_mul K) ?_).trans ?_
  · filter_upwards [ae_mono hle h.almost,ae_mono hle hm] with s hs hm'
    have hp := logarithmic_drift hf hs W hr hm' n
    rw [Real.sq_sqrt ht.1.le] at hp
    refine hp.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_abs_self _) hw)
      (add_nonneg zero_le_one (mul_nonneg ht.1.le hs.nonneg))).trans ?_)
    rw [Real.norm_of_nonneg hs.nonneg]
  rw [integral_const_mul,integral_add (integrable_const _) (hi.const_mul _),
    setIntegral_const,Real.volume_real_Ioc_of_le ht.1.le,sub_zero,smul_eq_mul,mul_one,
    integral_const_mul,← weight_identity ht.1]
  have hb := integral_mono_measure hle (ae_of_all _ fun _ => norm_nonneg _) h.total.norm
  exact (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb ht.1.le)) hk).trans_eq
      (by unfold K tracePrice; ring)

end EntropySupport
end FengWangKac.Boltzmann
