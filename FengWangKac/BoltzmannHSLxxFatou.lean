import FengWangKac.BoltzmannHSLxxSlice

/-! # Lower semicontinuity of the time-integrated budget -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Transport
open MeasureTheory
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type} {Ω : Type} [MeasurableSpace Ω]
variable {K L M T R C D ε η δ r s t u : ℝ} {y z v w : E}


open Continuation Continuation.Viscosity Continuation.Viscosity.Comparison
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

theorem Selection.envelope (h : Selection b γ f P₁ T u K L a₂)
    (hT : 0 ≤ T) :
    ∃ J : ℝ → ℝ, Measurable J ∧ Integrable J (times T) ∧
      ∀ᵐ t ∂times T, ∃ᶠ n in atTop, (a₂ n t).cost ≤ J t := by
  let z (t : ℝ) := liminf (fun n => ENNReal.ofReal (a₂ n t).cost) atTop
  have hm : Measurable z := by
    simp only [z,liminf_eq_iSup_iInf_of_nat]
    exact Measurable.iSup fun _ => Measurable.iInf fun n =>
      Measurable.iInf fun _ => ((h.steps n).strong Control.cost).measurable.ennreal_ofReal
  have he : (∫⁻ t, z t ∂times T) ≤ ENNReal.ofReal L :=
    (KacDiagonal.fatou_bound (fun n => (h.expected hT n).integrable)
      (fun n => .of_forall fun t => (a₂ n t).nonneg)).trans
        (liminf_le_of_frequently_le
          (Eventually.of_forall fun n => ENNReal.ofReal_le_ofReal (h.expected hT n).le).frequently)
  have hf := (he.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨fun t => 1+(z t).toReal,measurable_const.add hm.ennreal_toReal,
    (integrable_const _).add (integrable_toReal_of_lintegral_ne_top hm.aemeasurable hf),?_⟩
  filter_upwards [ae_lt_top hm hf] with t ht
  have h₁ : z t < ENNReal.ofReal (1+(z t).toReal) := by
    rw [ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg,ENNReal.ofReal_toReal ht.ne,add_comm]
    simpa using ENNReal.add_lt_add_left ht.ne zero_lt_one
  have h₂ : ∃ᶠ n in atTop, ENNReal.ofReal (a₂ n t).cost < ENNReal.ofReal (1+(z t).toReal) :=
    frequently_lt_of_liminf_lt (h := h₁)
  exact h₂.mono fun _ hn => (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hn.le

structure Admissible (T : ℝ) (g : ℝ → Velocity → ℝ) (J : ℝ → ℝ) : Prop where
  joint : Measurable (Function.uncurry g)
  measurable : Measurable J
  total : Integrable J (times T)
  almost : ∀ᵐ t ∂times T, Slice (g t) (J t)

theorem Selection.admissible_subsequence (h : Selection b γ f P₁ T u K L a₂)
    (W : Dynamics b γ) (hT : 0 ≤ T) (hL : 0 < L) (hP : CompleteList P₁) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ g J, Admissible T g J ∧
      ∀ᵐ t ∂times T, Tendsto (fun n => velocityL1 (a₂ (σ n) t).f (g t)) atTop (𝓝 0) := by
  obtain ⟨σ,hσ,Y,hm,hi,hn,ht⟩ := h.joint_subsequence W hT hL hP
  let a := a₂ ∘ σ
  have ha : Selection b γ f P₁ T u K L a := h.comp hσ
  obtain ⟨φ,hφ,hv⟩ := time_slices ha.steps hi ht
  obtain ⟨J,hJ,hc,hq⟩ := (ha.comp hφ).envelope hT
  refine ⟨σ ∘ φ,hσ.comp hφ,fun t v => Y (t,v),J,⟨hm,hJ,hc,?_⟩,hv⟩
  filter_upwards [hi.prod_right_ae,hv,hq] with t ht hv hq
  refine closed_slice (A := fun n => a (φ n) t)
    ⟨hm.comp measurable_prodMk_left,fun v => hn _,ht,?_⟩ hv hq
  exact mass_one_limit (fun n => (a (φ n) t).site.density) ht hv

theorem Selection.admissible (h : Selection b γ f P₁ T u K L a₂)
    (W : Dynamics b γ) (hT : 0 ≤ T) (hL : 0 < L) (hP : CompleteList P₁) :
    ∃ a, Selection b γ f P₁ T u K L a ∧ ∃ g J, Admissible T g J ∧
      ∀ᵐ t ∂times T, Tendsto (fun n => velocityL1 (a n t).f (g t)) atTop (𝓝 0) := by
  obtain ⟨σ,hσ,hh⟩ := h.admissible_subsequence W hT hL hP
  exact ⟨_,h.comp hσ,hh⟩

end Transport
end FengWangKac.Boltzmann
