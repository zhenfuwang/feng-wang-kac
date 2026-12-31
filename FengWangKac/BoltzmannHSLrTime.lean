import FengWangKac.BoltzmannHSLrCut

/-! # Absolute space-time integrability of the signed flux -/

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


theorem projection_l1 [SFinite μ] [SFinite μ'] {P : Ω × Ω' → ℝ} (hi : Integrable P (μ.prod μ')) :
    (∫ x, ‖∫ y, P (x,y) ∂μ'‖ ∂μ) ≤ ∫ z, ‖P z‖ ∂μ.prod μ' := by
  rw [integral_prod _ hi.norm]
  exact integral_mono hi.integral_prod_left.norm hi.norm.integral_prod_left
    (fun _ => norm_integral_le_integral_norm _)

theorem nested_l1 {W : Rate} (hi : Integrable F W.law) :
    (∫ v, ‖nested W F v‖) ≤ ∫ x, ‖F x‖ ∂W.law := by
  have hh : Integrable (fun x => W x * F x) events := W.pair.law_integrable.mp hi
  refine (projection_l1 (μ := (volume : Measure Velocity)) hh.integral_prod_left).trans ?_
  refine (projection_l1 hh).trans_eq ?_
  have he : (∫ x, ‖F x‖ ∂W.law) = ∫ x, W x * ‖F x‖ ∂events := W.pair.law_integral _
  rw [he]
  apply integral_congr_ae
  filter_upwards with x
  rw [norm_mul,Real.norm_of_nonneg (W.nonneg _)]

theorem difference_joint (hu : Measurable (Function.uncurry u)) :
    Measurable (fun z : ℝ × Event => difference (u z.1) z.2) := by
  have hm (P : Event → Pair) (hP : Measurable P) :
      Measurable (fun z : ℝ × Event => product (u z.1) (u z.1) (P z.2)) :=
    (hu.comp (measurable_fst.prodMk ((hP.comp measurable_snd).fst))).mul
      (hu.comp (measurable_fst.prodMk ((hP.comp measurable_snd).snd)))
  have ha : Measurable after := by
    rw [show after = before ∘ reversal from funext fun x => (before_reverse x).symm]
    exact measurable_fst.comp reversal.measurable
  exact (hm after ha).sub (hm before measurable_fst)

theorem flux_joint (b : Angular) (γ : ℝ) (hu : Measurable (Function.uncurry u)) :
    Measurable (fun z : ℝ × Velocity => flux b γ (u z.1) z.2) := by
  let T : ((ℝ × Velocity) × Velocity) × Direction → ℝ × Event :=
    fun z => (z.1.1.1,((z.1.1.2,z.1.2),z.2))
  have ht : Measurable T := by unfold T;fun_prop
  have hm := ((((full b γ).measurable.comp measurable_snd).mul (difference_joint hu)).comp ht)
  exact ((hm.stronglyMeasurable.integral_prod_right' (ν := surface)).integral_prod_right'
    (ν := volume)).measurable

namespace Scheme.Limit
variable {S : Scheme b γ f} (h : S.Limit φ u)
include h

theorem flux_l1 (ht : 0 ≤ t) :
    (∫ v, ‖flux b γ (u t) v‖) ≤ fluxPrice b γ f := by
  refine (nested_l1 (h.difference_integrable ht)).trans ?_
  simpa only [Real.norm_eq_abs] using (h.flux_bound ht).le

theorem spacetime (_ht : 0 ≤ t) :
    Integrable (fun z : ℝ × Velocity => flux b γ (u z.1) z.2)
      ((volume.restrict (Ioc 0 t)).prod volume) := by
  have hm := flux_joint b γ h.joint
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact flux_integrable (h.difference_integrable hr.1.le)
  · have hi : IntegrableOn (fun _ => fluxPrice b γ f) (Ioc 0 t) :=
      integrableOn_const measure_Ioc_lt_top.ne
    refine hi.mono' hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact h.flux_l1 hr.1.le

end Scheme.Limit

end Continuation.Viscosity
end FengWangKac.Boltzmann
