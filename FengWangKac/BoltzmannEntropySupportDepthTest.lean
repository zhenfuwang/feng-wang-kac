import FengWangKac.BoltzmannEntropySupportDepth

/-! # Bounded smooth approximations to the initial log density -/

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

def depthTest (hf : Appendix.Datum f C a L) (n : ℕ) : Observable := by
  have hd := (fraction_range n).1
  have hn := depth_nn hf
  have ha := hf.decay
  have hL := hf.nonneg
  have hr : ContDiff ℝ 2 (depth C f) := contDiff_const.sub hf.logarithm
  have hs : ContDiff ℝ 2 (fun v => soften (fraction n) (depth C f v)) :=
    hr.div (contDiff_const.add (contDiff_const.mul hr))
      (fun v => (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hd.le (hn v))).ne')
  refine ⟨_,L*(1+(fraction n*a)⁻¹),(fraction n)⁻¹,
    ⟨⟨hs.continuous.measurable,by positivity,depth_lipschitz hf hd⟩,hs,?_⟩⟩
  intro v
  have hv := hn v
  change soften _ _ ∈ _
  unfold soften
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ (by positivity),mul_add,inv_mul_cancel_left₀ hd.ne']
  exact le_add_of_nonneg_left (by positivity)

theorem depthTest_le (hf : Appendix.Datum f C a L) (n : ℕ) (v : Velocity) :
    (depthTest hf n).ψ v ≤ depth C f v :=
  div_le_self (depth_nn hf v)
    (le_add_of_nonneg_right (mul_nonneg (fraction_range n).1.le (depth_nn hf v)))

theorem depthTest_limit (hf : Appendix.Datum f C a L) (v : Velocity) :
    Tendsto (fun n => (depthTest hf n).ψ v) atTop (𝓝 (depth C f v)) := by
  change Tendsto (fun n => depth C f v / (1+fraction n * depth C f v)) _ _
  simpa using (tendsto_const_nhds (x := depth C f v) (f := atTop (α := ℕ))).div
    (tendsto_const_nhds.add (fraction_limit.mul_const (depth C f v)) (a := (1:ℝ)))
    (by simp)

theorem depth_integrable (hf : Appendix.Datum f C a L) (hg : Density g)
    (hi : Integrable (fun v => ‖v‖^2*g v)) :
    Integrable (fun v => depth C f v*g v) := by
  have hm : Measurable (depth C f) := measurable_const.sub hf.logarithm.continuous.measurable
  refine ((hg.integrable.const_mul (depth C f 0)).add
    ((hg.integrable.add hi).const_mul L)).mono'
      (hm.mul hg.measurable).aestronglyMeasurable ?_
  filter_upwards with v
  rw [Real.norm_of_nonneg (mul_nonneg (depth_nn hf v) (hg.nonneg _))]
  exact (mul_le_mul_of_nonneg_right (depth_le hf v) (hg.nonneg _)).trans_eq
    (by simp only [Pi.add_apply,linearEnergy]; ring)

theorem depth_scalar (hf : Appendix.Datum f C a L) (hg : Density g)
    (hi : Integrable (fun v => ‖v‖^2*g v)) :
    Tendsto (fun n => scalar (depthTest hf n).ψ g) atTop (𝓝 (scalar (depth C f) g)) := by
  refine tendsto_integral_of_dominated_convergence (fun v => depth C f v*g v)
    (fun n => ((depthTest hf n).int hg).aestronglyMeasurable)
    (depth_integrable hf hg hi) (fun n => ae_of_all _ fun v => ?_)
    (ae_of_all _ fun v => (depthTest_limit hf v).mul_const (g v))
  rw [Real.norm_of_nonneg (mul_nonneg ((depthTest hf n).regular.range v).1 (hg.nonneg v))]
  exact mul_le_mul_of_nonneg_right (depthTest_le hf n v) (hg.nonneg v)

end EntropySupport
end FengWangKac.Boltzmann
