import FengWangKac.BoltzmannHSUaiMass

/-! # Shifting power rates before angular interpolation -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace

namespace FengWangKac.Boltzmann.Continuation.Viscosity.FluxSpace
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {I α Q₀ q p x y z F G r₀ : ℝ}
variable {X : Spin}
variable {P : Spin × Velocity → ℝ}
open Fisher.Temporal.Dual

theorem radial_shift (γ α : ℝ) :
    radialLaw (γ+α) = (radialLaw γ).withDensity (fun r => ENNReal.ofReal (|r|^α)) := by
  have hm : Measurable (fun r : ℝ => ENNReal.ofReal (r ^ (γ+2))) := by fun_prop
  have hn : Measurable (fun r : ℝ => ENNReal.ofReal (|r|^α)) := by fun_prop
  rw [radialLaw,radialLaw,withDensity_smul_measure,← withDensity_mul _ hm hn]
  congr 1
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with r hr
  have hp : 0 < r := hr
  rw [Pi.mul_apply,abs_of_pos hp,← ENNReal.ofReal_mul (Real.rpow_nonneg hp.le _),
    ← Real.rpow_add hp,show γ+α+2 = γ+2+α by ring]

theorem joint_shift (γ α : ℝ) :
    (spinLaw (γ+α)).prod volume = ((spinLaw γ).prod volume).withDensity
      (fun p : Spin × Velocity => ENNReal.ofReal (|p.1.1|^α)) := by
  have hn : Measurable (fun r : ℝ => ENNReal.ofReal (|r|^α)) := by fun_prop
  have hm : Measurable (fun x : Spin => ENNReal.ofReal (|x.1|^α)) := by fun_prop
  rw [spinLaw,spinLaw,radial_shift,prod_withDensity_left hn,prod_withDensity_left hm]

theorem shift_expected (hm : Measurable P) (hn : ∀ x, 0 ≤ P x)
    (h : Expected ((spinLaw (γ+α)).prod volume) P K) :
    Expected ((spinLaw γ).prod volume) (fun p => |p.1.1|^α * P p) K := by
  have hK := (integral_nonneg hn).trans h.le
  refine expected_extended ((measurable_fst.fst.abs.pow_const _).mul hm)
    (fun p => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hn _)) hK ?_
  have h₀ := extended_expected hn h
  have hc : Measurable (fun p : Spin × Velocity => ENNReal.ofReal (|p.1.1|^α)) := by fun_prop
  rw [joint_shift,lintegral_withDensity_eq_lintegral_mul _ hc hm.ennreal_ofReal] at h₀
  simpa only [Pi.mul_apply,ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _)] using h₀

theorem weighted_expected (hκ : κ ∈ Icc γ (-2)) (hα : α ≤ 0)
    (hm : Measurable P) (hn : ∀ x, 0 ≤ P x)
    (h₁ : Expected ((spinLaw (γ+α)).prod volume) P K)
    (h₂ : Expected ((spinLaw (-2)).prod volume) P M) :
    Expected ((spinLaw κ).prod volume) (fun p => |p.1.1|^α * P p) (K+M) := by
  rw [show γ+α = κ+(γ+α-κ) by ring] at h₁
  rw [show (-2:ℝ) = κ+(-2-κ) by ring] at h₂
  refine ((shift_expected hm hn h₁).add (shift_expected hm hn h₂)).mono_ae
    ((measurable_fst.fst.abs.pow_const _).mul hm)
    (ae_of_all _ fun x => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hn _)) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (spinLaw_pos κ)] with x hx
  have hp : 0 < |x.1.1| := abs_pos.mpr (ne_of_gt hx)
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (hn x)
  rcases le_total |x.1.1| 1 with h|h
  · exact (Real.rpow_le_rpow_of_exponent_ge hp h (show γ+α-κ ≤ α by
      linarith [hκ.1])).trans (le_add_of_nonneg_right (by positivity))
  exact (Real.rpow_le_rpow_of_exponent_le h (show α ≤ -2-κ by
    linarith [hκ.2])).trans (le_add_of_nonneg_left (by positivity))

end FengWangKac.Boltzmann.Continuation.Viscosity.FluxSpace
