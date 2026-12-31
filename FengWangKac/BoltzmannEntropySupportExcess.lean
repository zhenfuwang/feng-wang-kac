import FengWangKac.BoltzmannEntropySupportLog

/-! # The variational estimate controls the full relative entropy including at zeros -/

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

def entropyExcess (g : Velocity → ℝ) (v : Velocity) :=
  g v * log (g v / reference v) - (g v - reference v)

theorem entropyExcess_nn (hg : Density g) (v : Velocity) : 0 ≤ entropyExcess g v := by
  have hp := reference_density.pos v
  rw [entropyExcess,sub_nonneg]
  rcases (hg.nonneg v).eq_or_lt with h|h
  · simp only [← h,zero_mul,zero_sub]
    exact neg_nonpos.mpr hp.le
  have he := Real.log_le_sub_one_of_pos (div_pos hp h)
  rw [log_div hp.ne' h.ne'] at he
  rw [log_div h.ne' hp.ne']
  linarith only [(le_div_iff₀ h).mp (le_sub_iff_add_le.mp he)]

theorem log_upper (hg : Density g) (hd : 0 < δ) (v : Velocity) :
    entropyExcess g v ≤ logarithm δ g v * g v + log δ * g v - (g v - reference v) := by
  rw [entropyExcess,sub_le_sub_iff_right,← add_mul,mul_comm (g v)]
  have hp := reference_density.pos v
  rcases (hg.nonneg v).eq_or_lt with h|h
  · simp [← h]
  refine mul_le_mul_of_nonneg_right ?_ h.le
  rw [logarithm,← Real.log_mul (zero_lt_one.trans_le (log_argument hd h.le)).ne' hd.ne']
  refine Real.log_le_log (div_pos h hp) ?_
  rw [add_mul,one_mul,mul_comm δ (reference v),← div_div,
    div_mul_cancel₀ _ hd.ne']
  exact le_add_of_nonneg_left hd.le

theorem Variational.excess (h : Variational D g) (hg : Density g) (hd : 0 < δ) :
    Expected volume (entropyExcess g) (D + log (1+δ)) := by
  have he := h.smoothed hg hd
  have hi := hg.integrable.const_mul (log δ)
  have hj := hg.integrable.sub' reference_density.integrable
  have hp : Integrable (fun v => logarithm δ g v * g v + log δ * g v) :=
    he.integrable.add hi
  have hm := hg.measurable
  have hr : Measurable reference := thermal_input.smooth.continuous.measurable
  have hq := (hp.sub' hj).mono'
    (show Measurable (entropyExcess g) by unfold entropyExcess; fun_prop).aestronglyMeasurable
    (ae_of_all _ fun v => (Real.norm_of_nonneg (entropyExcess_nn hg v)).trans_le
      (log_upper hg hd v))
  refine ⟨hq,(integral_mono hq (hp.sub' hj) (log_upper hg hd)).trans ?_⟩
  rw [integral_sub hp hj,integral_add he.integrable hi,integral_const_mul,
    integral_sub hg.integrable reference_density.integrable,hg.mass,reference_density.mass,
    mul_one,sub_self,sub_zero]
  refine (add_le_add he.le (le_refl (log δ))).trans_eq ?_
  rw [add_assoc,← Real.log_mul (by positivity) hd.ne',add_mul,one_mul,inv_mul_cancel₀ hd.ne',
    add_comm δ 1]

theorem Variational.entropy (h : Variational D g) (hg : Density g) :
    Expected volume (fun v => g v*log (g v/reference v)) (D) := by
  have hi := (h.excess hg zero_lt_one).integrable
  have hj := hg.integrable.sub' reference_density.integrable
  have hx : (fun v => g v*log (g v/reference v)) = fun v =>
      entropyExcess g v + (g v-reference v) := by
    funext v
    exact (sub_add_cancel _ _).symm
  rw [hx]
  refine ⟨hi.add hj,?_⟩
  rw [integral_add hi hj,integral_sub hg.integrable reference_density.integrable,
    hg.mass,reference_density.mass,sub_self,add_zero]
  have hl := (((fraction_limit.const_add 1).log (by norm_num)).const_add (D))
  rw [add_zero,Real.log_one,add_zero] at hl
  exact ge_of_tendsto' hl (fun n => (h.excess hg (fraction_range n).1).le)

theorem Gibbs.excess (h : Gibbs f g) (hg : Density g) (hd : 0 < δ) :
    Expected volume (entropyExcess g) (initialCost f + log (1+δ)) :=
  h.variational.excess hg hd

theorem Gibbs.entropy (h : Gibbs f g) (hg : Density g) :
    Expected volume (fun v => g v*log (g v/reference v)) (initialCost f) :=
  h.variational.entropy hg

theorem approximate_entropy (hg : Density g) (hd : 0 < δ) :
    ∃ p : Observable, initialCost g + log (normalization p) < scalar p.ψ g + δ := by
  by_contra! hh
  have h : Variational (initialCost g - δ) g := by
    intro p
    linarith only [hh p]
  have he : initialCost g ≤ initialCost g - δ := (h.entropy hg).le
  linarith only [he,hd]

end EntropySupport
end FengWangKac.Boltzmann
