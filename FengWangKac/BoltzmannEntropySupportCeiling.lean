import FengWangKac.BoltzmannEntropySupportCenter

/-! # An entropy threshold with a finite-sample error of order one over N -/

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

def ceiling (R : ℝ) (V : Configuration n) := exp (n*R) * tensorDensity reference V

theorem ceiling_profile (R : ℝ) : ceiling (n := n) R =
    profile (exp R * thermalScale 1) (1/(2*1)) := by
  funext V
  rw [ceiling,Real.exp_nat_mul,profile,tensorDensity,tensorDensity]
  simp only [bell,reference,thermal,sub_zero,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,mul_assoc]

theorem excess_point (hf : PositiveDensity f) (hn : 0 < (n:ℝ)) (hd : 0 < δ)
    (V : Configuration n) :
    max (tensorDensity f V-ceiling (initialCost f+δ) V) 0 ≤
      ((n*δ)^2)⁻¹ * (sampleSum (centeredLog f) V ^ 2 * tensorDensity f V) := by
  have hp := tensorDensity_pos hf.pos V
  refine max_le ?_ (by positivity)
  rcases le_or_gt (tensorDensity f V) (ceiling (initialCost f+δ) V) with he|he
  · exact (sub_nonpos.mpr he).trans (by positivity)
  have hg := tensorDensity_pos reference_density.pos V
  have hc := Real.log_lt_log (show 0 < ceiling (initialCost f+δ) V from
    mul_pos (exp_pos _) hg) he
  rw [ceiling,Real.log_mul (exp_pos _).ne' hg.ne',Real.log_exp] at hc
  have hq : n*δ ≤ sampleSum (centeredLog f) V := by
    linarith only [hc,likelihood hf V]
  refine (sub_le_self _ (mul_nonneg (exp_pos _).le hg.le)).trans ?_
  rw [← mul_assoc]
  exact le_mul_of_one_le_left hp.le ((one_le_inv_mul₀ (by positivity)).mpr
    (pow_le_pow_left₀ (by positivity) hq _))

theorem excess_bound (hf : LogSlice f c C a A L) (hn : 0 < (n:ℝ)) (hd : 0 < δ) :
    (∫ V : Configuration n, max (tensorDensity f V-ceiling (initialCost f+δ) V) 0) ≤
      (spread f/δ^2)/(n:ℝ) := by
  have hm : Measurable (tensorDensity (N := n) f) := by
    have hp := hf.continuous.measurable
    unfold tensorDensity
    fun_prop
  have hg : Measurable (ceiling (n := n) (initialCost f+δ)) := by
    rw [ceiling_profile]
    unfold profile tensorDensity bell
    fun_prop
  have he := (centered_sum hf.density (centered hf).1 (centered hf).2
    (centered_square hf) n).scale (by positivity : 0 ≤ ((n*δ)^2)⁻¹)
  refine (he.mono ((hm.sub hg).max measurable_const) (fun _ => le_max_right _ _)
    (excess_point hf.density hn hd)).le.trans_eq ?_
  unfold spread
  field_simp

end EntropySupport
end FengWangKac.Boltzmann
