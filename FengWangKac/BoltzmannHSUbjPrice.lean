import FengWangKac.BoltzmannHSUbiChaos

/-! # Averaged inverse-square estimates for the gradient of a smooth approximant -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}
variable {J : ℝ} {W' : Rate} {E : Event → ℝ}

open ParticleFI ParticleFI.Marginal KacFisherPropagation
variable {seq : ℕ → Velocity → ℝ} {ρ₀ : ℝ}
variable {U₀ : ∀ k, ℝ → Configuration k → ℝ} {r₁ : ℕ → ℝ}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : ∀ k, Configuration k → ℝ}
variable {F₁ : ℕ → Configuration k → ℝ} {i j₁ : Fin k}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Λ₀ : DeFinetti Y I} {σ : Direction}
variable {P₁ : Configuration (k+1) → ℝ} {i₁ : Fin (k+1)} {V : Configuration k}

variable {Φ₁ Φ₂ Q Z₁ : ℝ → ℝ} {p₀ : Polynomial ℝ}
variable {A₀ : Mixture b γ f I U₀}
variable {τ₀ a₀ a₁ q₀ q₁ r₂ r₃ : ℝ}
variable {a₀' a₁' q₀' q₁' : Velocity → ℝ} {V₁ : ℝ → Velocity → ℝ}
variable {χ : ℝ → ℝ → ℝ}
variable {A₁ : Velocity → ℝ}

open Fluctuation

variable {K₀ K₁ L₁ B₁ E₁ : ℝ}
variable {D₀ : Parameters γ κ n} {D₁ : ℕ → Parameters γ κ n}
variable {B₂ E₂ : ℝ → ℝ} {X₁ : ℕ → ℝ → ℝ}

def slopePrice (g : Velocity → ℝ) (w : Velocity) :=
  ∫ z, potential (-2) (Temporal.slope g) w z

theorem slopePrice_nn (g : Velocity → ℝ) (w : Velocity) : 0 ≤ slopePrice g w :=
  integral_nonneg fun _ => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (slope_nonneg _ _)

theorem slopePrice_integrable (hg : LogSlice g c C a A L) (w : Velocity) :
    Expected volume (potential (-2) (Temporal.slope g) w) (slopePrice g w) := by
  let F := fun z : Velocity => Temporal.slope g (w-z)
  have hm : Continuous F := (slope_continuous hg).comp (continuous_const.sub continuous_id)
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:Velocity) 1).exists_bound_of_continuousOn
    hm.continuousOn
  have hN := (norm_nonneg (F 0)).trans (hM 0 (by simp))
  have hi : Integrable F := (integrable_comp_sub_left _ w).mpr (slope_expected hg le_rfl).integrable
  have hq : VerySoft (-2) := ⟨by norm_num,le_rfl⟩
  refine ⟨((hq.localPower_integrable.const_mul M).add hi).mono'
    ((measurable_id.norm.pow_const _).mul hm.measurable).aestronglyMeasurable
      (ae_of_all _ fun z => ?_),le_rfl⟩
  have hz : 0 ≤ F z := slope_nonneg _ _
  change ‖‖z‖^(-2:ℝ) * F z‖ ≤ M * localPower (-2) z + F z
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hz)]
  by_cases h : ‖z‖ < 1
  · refine le_add_of_le_of_nonneg ?_ hz
    rw [localPower,indicator_of_mem (show ‖z‖ ∈ Iio (1:ℝ) from h),mul_comm M]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM z
      (by simpa [Metric.mem_closedBall] using h.le))) (by positivity)
  exact le_add_of_nonneg_of_le (mul_nonneg hN (localPower_nonneg _ _))
    (mul_le_of_le_one_left hz
      (Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_gt h) (by norm_num)))

theorem slopePrice_average (hg : LogSlice g c C a A L) (hi : Fisher.information g ≤ I)
    (hf : Density f) (hk : InverseBound f K) (hK : 0 ≤ K) :
    Expected volume (fun w => f w * slopePrice g w) (K*(1+I)) := by
  let P := fun z : Pair => Temporal.slope g z.1 * (inverse (z.1-z.2) * f z.2)
  have hm : Measurable P := ((slope_continuous hg).measurable.comp measurable_fst).mul
    ((inverse_meas.comp (measurable_fst.sub measurable_snd)).mul (hf.measurable.comp measurable_snd))
  have hn (z : Pair) : 0 ≤ P z := mul_nonneg (slope_nonneg _ _)
    (mul_nonneg (inverse_nn _) (hf.nonneg _))
  have he (v : Velocity) : Expected volume (fun w => P (v,w)) (K*Temporal.slope g v) := by
    rw [mul_comm]
    have hh : (fun w => P (v,w)) =
        fun w => Temporal.slope g v * (inverse (w-v) * f w) := by
      funext w
      simp only [P,inverse,norm_sub_rev v w]
    rw [hh]
    exact (hk v).scale (slope_nonneg _ _)
  have hj := Temporal.joint hm hn ((slope_expected hg hi).scale hK)
    (ae_of_all _ he)
  have hh : Expected volume (fun w => ∫ v, P (v,w)) (K*(1+I)) :=
    ⟨hj.integrable.integral_prod_right,(integral_prod_symm _ hj.integrable).symm.trans_le hj.le⟩
  have heq : (fun w => ∫ v, P (v,w)) = fun w => f w * slopePrice g w := by
    funext w
    rw [← integral_sub_left_eq_self (μ := (volume : Measure Velocity)) (x' := w),slopePrice,← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only [P,potential,inverse]
    rw [show w-z-w = -z by abel,norm_neg,Real.rpow_neg (norm_nonneg _),Real.rpow_two]
    ring
  rwa [heq] at hh

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
