import FengWangKac.BoltzmannScorePowerYoung

/-! # Bounded multipliers for weakly convergent density gradients -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace ScorePower
open Appendix.ClassicalUpgrade hiding sample
open Fisher Fisher.LocalCap Appendix.Regularized Appendix.Regularized.Transport
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x y z ξ ζ h : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i j k : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y H N Z G E Q p q θ c₀ A₀ R₀ L₀ : ℝ}
variable {J J' : Spin} {V W : Frame} {e e' σ : Direction}
variable {F : Spin → ℝ} {ψ : ℝ → ℝ} {P₀ : ℝ → Spin → ℝ}
open LocalMass.Interior.Bootstrap.Flow

variable {V₀ : Velocity → Velocity} {W₀ : Velocity → ℝ}

def multiplier (k : ℕ) (ν₀ : ℝ) (g : Velocity → ℝ) (V₀ : Velocity → Velocity) (v : Velocity) :=
  bracket v ^ k * ‖weakScore g V₀ v‖ ^ ν₀

def mask (n : ℕ) (W₀ : Velocity → ℝ) (v : Velocity) :=
  if W₀ v ≤ (n:ℝ) then W₀ v else 0

def moving (W₀ g f : Velocity → ℝ) (v : Velocity) :=
  √(W₀ v * (min (g v) (f v) / f v))

theorem multiplier_nn (k : ℕ) (ν₀ : ℝ) (g : Velocity → ℝ)
    (V₀ : Velocity → Velocity) (v : Velocity) :
    0 ≤ multiplier k ν₀ g V₀ v :=
  mul_nonneg (pow_nonneg (bracket_pos v).le _) (by positivity)

theorem multiplier_meas (hg : Measurable g) (hv : Measurable V₀) (k : ℕ) (ν₀ : ℝ) :
    Measurable (multiplier k ν₀ g V₀) := by
  have hw : Measurable (weakScore g V₀) := hg.sqrt.inv.smul hv
  have hc : Continuous bracket := by unfold bracket; fun_prop
  exact (hc.pow k).measurable.mul (hw.norm.pow_const ν₀)

theorem mask_nn (hw : ∀ v, 0 ≤ W₀ v) (n : ℕ) (v : Velocity) :
    0 ≤ mask n W₀ v := by unfold mask; split <;> simp [hw]

theorem mask_le (n : ℕ) (W₀ : Velocity → ℝ) (v : Velocity) :
    mask n W₀ v ≤ (n:ℝ) := by unfold mask; split <;> simp_all

theorem mask_meas (hw : Measurable W₀) (n : ℕ) : Measurable (mask n W₀) :=
  Measurable.ite (measurableSet_le hw measurable_const) hw measurable_const

theorem moving_scalar (h : S.Limit φ u) (ht : 0 ≤ t) (hw : Measurable W₀)
    (hn : ∀ v, 0 ≤ W₀ v) (hb : ∀ v, W₀ v ≤ B) :
    Scalar volume (fun n => moving W₀ (u t) (S.path (φ n) t)) (fun v => √(W₀ v)) (√B) := by
  have hv := h.varying ht
  refine ⟨fun n => ?_,hw.sqrt,fun n v => ?_,fun v => ?_,?_⟩
  · exact (hw.mul ((hv.limit.min (hv.measurable n)).div (hv.measurable n))).sqrt
  · unfold moving
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_sqrt (le_trans (mul_le_of_le_one_right (hn v) ?_) (hb v))
    exact (div_le_one ((S.positive _ ht).pos v)).mpr (min_le_right _ _)
  · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (hb _)
  filter_upwards [h.positive_ae ht,h.pointwise t ht] with v hv' ht'
  have he := ((((tendsto_const_nhds (x := u t v)).min ht').div ht' hv'.ne').const_mul
    (W₀ v)).sqrt
  simpa only [moving,min_self,div_self hv'.ne',mul_one] using he

theorem score_square (hp : 0 < g v) (V₀ : Velocity → Velocity) :
    g v * ‖weakScore g V₀ v‖ ^ 2 = ‖V₀ v‖ ^ 2 := by
  rw [weakScore,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,Real.sq_sqrt hp.le,
    ← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]

end ScorePower
end FengWangKac.Boltzmann.Continuation.Viscosity
