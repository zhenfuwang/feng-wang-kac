import FengWangKac.BoltzmannRelaxationGradient

/-! # Uniform control of L1 translations by averaging the directional derivative -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Relaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}
variable {x₀ y₀ x₁ y₁ x₂ y₂ X₀ Y₀ G₁ K₂ a₀ b₀ d₀' δ₀ : ℝ} {i₁ j₁ : ℕ}
variable {seq : ℕ → Velocity → ℝ} {times : ℕ → ℝ}
variable {U₀ : Orthogonal} {κ : Velocity → ℝ} {φ₀ : ℕ → ℕ} {p₀ : Pair} {a₁ a₂ s₁ s₂ : ℝ}

theorem average_bound [SFinite π₀] {P : ι → Velocity → ℝ} {Q : ι → ℝ}
    (hm : Measurable (Function.uncurry P)) (hp : ∀ x v, 0 ≤ P x v)
    (he : ∀ x, Expected volume (P x) (Q x)) (hq : Expected π₀ Q B)
    (hf : ∀ v, 0 ≤ f v) (hb : ∀ v, f v ≤ ∫ x, P x v ∂π₀) :
    (∫ v, f v) ≤ B := by
  have hi : Integrable (Function.uncurry P) (π₀.prod volume) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun x => (he x).integrable,?_⟩
    refine hq.integrable.mono' (hm.stronglyMeasurable.norm.integral_prod_right'
      ).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    simp_rw [Function.uncurry,Real.norm_of_nonneg (hp _ _)]
    exact (he x).le
  refine (integral_mono_of_nonneg (ae_of_all _ hf) hi.integral_prod_right
    (ae_of_all _ hb)).trans ?_
  simp only [Function.uncurry]
  rw [← integral_integral_swap hi]
  exact (integral_mono hi.integral_prod_left hq.integrable fun x => (he x).le).trans hq.le

theorem translation (hc : ContDiff ℝ 1 f)
    (hg : Expected volume (fun v => ‖fderiv ℝ f v‖) B) (z : Velocity) :
    (∫ v, |f (v-z)-f v|) ≤ ‖z‖ * B := by
  have hh := hc.continuous_fderiv le_rfl
  refine average_bound (π₀ := volume.restrict (Ioc (0:ℝ) 1))
    (P := fun s v => ‖z‖ * ‖fderiv ℝ f (v-s • z)‖) (Q := fun _ => ‖z‖ * B)
    (Continuous.measurable (by unfold Function.uncurry; fun_prop))
    (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun s => ?_)
    ⟨integrable_const _,?_⟩ (fun _ => abs_nonneg _) (fun v => translate_point hc v z)
  · refine ⟨(hg.integrable.comp_sub_right (s • z)).const_mul _,?_⟩
    rw [integral_const_mul,integral_sub_right_eq_self
      (f := fun v => ‖fderiv ℝ f v‖) (s • z)]
    exact mul_le_mul_of_nonneg_left hg.le (norm_nonneg _)
  · rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le zero_le_one,sub_zero,one_mul]

end Relaxation

end FengWangKac.Boltzmann
