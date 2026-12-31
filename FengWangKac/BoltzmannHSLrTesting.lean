import FengWangKac.BoltzmannHSLrAngular

/-! # Testing the strong collision operator by bounded observables -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory LongTime Appendix
open Sharp.Sobolev

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {q : ℝ → Velocity → ℝ} {γ' : ℝ}
variable {G J H : Velocity → Velocity} {Gs : ℕ → Velocity → Velocity}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {μ' : Measure Ω'}
variable {V W : Ω → Velocity} {Vs Ws : ℕ → Ω → Velocity}
variable {𝒰 : Ultrafilter ℕ}

variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}


open Appendix.Regularized

variable {W₀ : Rate} {F F' : Event → ℝ} {X₀ : Spin}
variable {V₀ : Event} {M₀ : ℝ≥0∞}


theorem collision_eq (W : Rate) (f : Velocity → ℝ) :
    Q W f f = nested W (difference f) := by
  funext v
  rw [Q_eq]
  rfl

theorem flux_eq (b : Angular) (γ : ℝ) (f : Velocity → ℝ) :
    flux b γ f = Q (full b γ) f f := (collision_eq _ _).symm

theorem nested_test (W : Rate) (F : Event → ℝ) (ψ : Velocity → ℝ) (v : Velocity) :
    nested W (fun x => ψ (before x).1 * F x) v = ψ v * nested W F v := by
  unfold nested
  simp only [before]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with σ
  ring

theorem collision_test {W : Rate} (hi : Integrable (difference f) W.law)
    (hm : Measurable ψ) (hu : ∀ v, ‖ψ v‖ ≤ B) :
    (∫ v, ψ v * Q W f f v) =
      ∫ x, W x * (ψ (before x).1 * difference f x) ∂events := by
  have hj := hi.bdd_mul ((hm.comp (show Measurable (fun x : Event => (before x).1)
    from measurable_fst.fst)).aestronglyMeasurable) ⟨B,fun _ => hu _⟩
  have hh : (∫ x, ψ (before x).1 * difference f x ∂W.law) =
      ∫ x, W x * (ψ (before x).1 * difference f x) ∂events := W.pair.law_integral _
  simp only [Function.comp_apply] at hj
  rw [← hh,← integral_nested hj,collision_eq]
  simp_rw [nested_test]

theorem cutoff_transfer {W : Rate} (hi : Integrable F (full b γ).law)
    (hm : Measurable F) (hw : ∀ x, W x ≤ full b γ x) : Integrable F W.law := by
  rw [show W.law = W.pair.law by rfl,W.pair.law_integrable]
  have hh : Integrable (fun x => full b γ x * F x) events :=
    (full b γ).pair.law_integrable.mp hi
  refine hh.mono (W.measurable.mul hm).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  change ‖W x * F x‖ ≤ ‖full b γ x * F x‖
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (W.nonneg _),
    Real.norm_of_nonneg ((full b γ).nonneg _)]
  exact mul_le_mul_of_nonneg_right (hw x) (norm_nonneg _)

theorem cutoff_integral (hb : b.Folded) (hi : Integrable F (full b γ).law)
    (hm : Measurable F) :
    Tendsto (fun ε => ∫ x, cutoff b γ ε x * F x ∂events) (𝓝[>] (0:ℝ))
      (𝓝 (∫ x, full b γ x * F x ∂events)) := by
  have hh : Integrable (fun x => full b γ x * F x) events :=
    (full b γ).pair.law_integrable.mp hi
  refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun ε =>
    ((cutoff b γ ε).measurable.mul hm).aestronglyMeasurable) ?_ hh.norm ?_
  · filter_upwards with ε
    filter_upwards with x
    rw [norm_mul,norm_mul,Real.norm_of_nonneg ((cutoff b γ ε).nonneg _),
      Real.norm_of_nonneg ((full b γ).nonneg _)]
    exact mul_le_mul_of_nonneg_right (cutoff_le _ _ _ _) (norm_nonneg _)
  · filter_upwards with x
    exact tendsto_const_nhds.congr' ((eventually_full hb γ x).mono fun ε hε =>
      congrArg (· * F x) hε.symm)

theorem flux_test_limit (hf : Density f) (hb : b.Folded)
    (hi : Integrable (difference f) (full b γ).law)
    (hm : Measurable ψ) (hu : ∀ v, ‖ψ v‖ ≤ B) :
    Tendsto (fun ε => ∫ v, ψ v * Q (cutoff b γ ε) f f v) (𝓝[>] (0:ℝ))
      (𝓝 (∫ v, ψ v * flux b γ f v)) := by
  have h₀ : Measurable (fun x : Event => ψ (before x).1) := hm.comp measurable_fst.fst
  have hj := hi.bdd_mul h₀.aestronglyMeasurable ⟨B,fun _ => hu _⟩
  have hp ε := cutoff_transfer hi (difference_meas hf.measurable) (cutoff_le b γ ε)
  rw [flux_eq,collision_test hi hm hu]
  simp_rw [fun ε => collision_test (hp ε) hm hu]
  exact cutoff_integral hb hj (h₀.mul (difference_meas hf.measurable))

end Continuation.Viscosity
end FengWangKac.Boltzmann
