import FengWangKac.BoltzmannRenewalStrong

/-! # Uniform lower control of an unbounded nonnegative test near its base density -/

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

theorem test_tail (hf : Density f) (hm : Measurable ψ) (hp : ∀ v, 0 ≤ ψ v)
    (hi : Integrable (fun v => ψ v*f v)) (he : 0 < ε) :
    ∃ n : ℕ, 0 < (n:ℝ) ∧ Integrable (fun v => max (ψ v - n) 0 * f v) ∧
      (∫ v, max (ψ v - n) 0 * f v) < ε := by
  have hb (n : ℕ) (v : Velocity) : ‖max (ψ v - n) 0 * f v‖ ≤ ψ v*f v := by
    rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (hf.nonneg _))]
    exact mul_le_mul_of_nonneg_right (max_le (sub_le_self _ (Nat.cast_nonneg _)) (hp v))
      (hf.nonneg v)
  have hm' (n : ℕ) : Measurable (fun v => max (ψ v - n) 0 * f v) :=
    ((hm.sub measurable_const).max measurable_const).mul hf.measurable
  have ht : Tendsto (fun n : ℕ => ∫ v, max (ψ v - n) 0 * f v) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (fun v => ψ v * f v)
      (fun n => (hm' n).aestronglyMeasurable) hi (fun n => ae_of_all _ (hb n))
      (f := fun _ => (0:ℝ)) (ae_of_all _ (fun v => by
        apply tendsto_const_nhds.congr'
        filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
          (eventually_ge_atTop (ψ v))] with n hn
        simp [max_eq_right (sub_nonpos.mpr hn)]))
    simpa only [integral_zero] using h
  obtain ⟨n,hn,hn'⟩ := ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop 0) |>.and (ht.eventually (gt_mem_nhds he))).exists
  exact ⟨n,hn,hi.mono' (hm' n).aestronglyMeasurable (ae_of_all _ (hb n)),hn'⟩

theorem lower_control (hf : Density f) (hm : Measurable ψ) (hp : ∀ v, 0 ≤ ψ v)
    (hi : Integrable (fun v => ψ v*f v)) (he : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ g, Density g → Integrable (fun v => ψ v*g v) →
      velocityL1 g f < δ → scalar ψ f - scalar ψ g < ε := by
  obtain ⟨n,hn,hj,hb⟩ := test_tail hf hm hp hi (half_pos he)
  refine ⟨ε/2/n,by positivity,fun g hg hk hh => ?_⟩
  have hu : Integrable (fun v => |g v-f v|) := (hg.integrable.sub hf.integrable).abs
  have hy : Integrable (fun v => max (ψ v - n) 0 * f v + ψ v*g v) := hj.add hk
  have ht : scalar ψ f ≤ ∫ v, (max (ψ v - n) 0 * f v + ψ v*g v) + n * |g v-f v| := by
    refine integral_mono hi (hy.add (hu.const_mul _)) (fun v => ?_)
    have h₁ := le_max_left (ψ v-n) 0
    have h₂ := max_le (sub_le_self (ψ v) hn.le) (hp v)
    have h₃ := neg_le_abs (g v-f v)
    have h₄ := mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr h₂)
    have h₅ := mul_le_mul_of_nonneg_right (show ψ v-max (ψ v-n) 0 ≤ n by linarith only [h₁])
      (abs_nonneg (g v-f v))
    linarith only [h₄,h₅,mul_nonneg (le_max_right (ψ v-n) 0) (hg.nonneg v)]
  rw [integral_add hy (hu.const_mul _),integral_add hj hk,integral_const_mul] at ht
  unfold scalar at ht ⊢
  unfold velocityL1 at hh
  linarith only [ht,hb,(lt_div_iff₀ hn).mp hh]

end Renewal
end FengWangKac.Boltzmann
