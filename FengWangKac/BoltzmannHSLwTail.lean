import FengWangKac.BoltzmannHSLwEquation
import FengWangKac.BoltzmannHSLxChord

/-! # Angular approximation with a finite first moment -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

open MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ} {i j : Fin n} {V W : Configuration n} {p : Pair} {σ e d : Direction}
variable {F G H : Configuration n → ℝ} {x y z : State n} {C : Set (State n)}
variable {b : Angular} {γ ε δ Λ c h s t a r M K L : ℝ}

variable {τ u ν₀ l D : ℝ} {β : ℝ → ℝ}
variable {f g q : C(Direction, ℝ)} {R : Orthogonal}

/-- First angular moment, in surface coordinates. -/
structure First (b : Angular) : Prop where
  folded : b.Folded
  moment : ∀ e : Direction, Integrable (fun σ => b (dot e σ) * arccos (dot e σ)) surface

theorem first_of_power {θ : ℝ} (hb : PowerAngles b β ν₀ θ c D) (hn : ν₀ < 1) :
    First b := by
  refine ⟨hb.folded,fun e => ?_⟩
  simpa only [powerWeight,Real.rpow_one] using hb.power_integrable hn e

theorem First.cut (hb : First b) (ε : ℝ) : First (angleCut b ε) := by
  refine ⟨angleCut_folded hb.folded _, fun e => (hb.moment e).mono' ?_ ?_⟩
  · exact ((((angleCut b ε).measurable.comp (measurable_dot e)).mul
      (measurable_arccos.comp (measurable_dot e)))).aestronglyMeasurable
  filter_upwards with σ
  rw [Real.norm_of_nonneg (mul_nonneg ((angleCut b ε).nonneg _) (arccos_nonneg _))]
  exact mul_le_mul_of_nonneg_right (angleCut_le b ε _) (arccos_nonneg _)

def missed (b : Angular) (ε x : ℝ) := (b x - angleCut b ε x) * arccos x

def tail (b : Angular) (ε : ℝ) := ∫ σ, missed b ε (dot pole σ) ∂surface

theorem missed_nonneg (b : Angular) (ε x : ℝ) : 0 ≤ missed b ε x :=
  mul_nonneg (sub_nonneg.mpr (angleCut_le _ _ _)) (arccos_nonneg _)

theorem missed_bound (b : Angular) (ε x : ℝ) :
    ‖missed b ε x‖ ≤ b x * arccos x := by
  rw [Real.norm_of_nonneg (missed_nonneg _ _ _)]
  exact mul_le_mul_of_nonneg_right (sub_le_self _ ((angleCut b ε).nonneg _)) (arccos_nonneg _)

theorem missed_meas (b : Angular) (ε : ℝ) (e : Direction) :
    Measurable (fun σ => missed b ε (dot e σ)) :=
  ((b.measurable.sub (angleCut b ε).measurable).comp (measurable_dot e)).mul
    (measurable_arccos.comp (measurable_dot e))

theorem missed_integrable (hb : First b) (ε : ℝ) (e : Direction) :
    Integrable (fun σ => missed b ε (dot e σ)) surface :=
  (hb.moment e).mono' (missed_meas _ _ _).aestronglyMeasurable
    (ae_of_all _ fun _ => missed_bound _ _ _)

theorem tail_nonneg (b : Angular) (ε : ℝ) : 0 ≤ tail b ε :=
  integral_nonneg fun _ => missed_nonneg _ _ _

theorem tail_eq (b : Angular) (ε : ℝ) (e : Direction) :
    (∫ σ, missed b ε (dot e σ) ∂surface) = tail b ε :=
  angular_integral _ _ _

theorem eventually_eq (hb : b.Folded) (x : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), angleCut b ε x = b x := by
  filter_upwards [eventually_good_cut hb,eventually_angle hb x] with ε he hh
  rw [angleCut_eq he.positive,hh]

theorem tail_limit (hb : First b) : Tendsto (tail b) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have he : (0:ℝ) = ∫ _ : Direction, (0:ℝ) ∂surface := by simp
  conv_rhs => arg 1; rw [he]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun σ => b (dot pole σ) * arccos (dot pole σ))
    (Eventually.of_forall fun _ => (missed_meas _ _ _).aestronglyMeasurable)
    (Eventually.of_forall fun _ => ae_of_all _ fun _ => missed_bound _ _ _)
    (hb.moment pole) ?_
  filter_upwards with σ
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_eq hb.folded (dot pole σ)] with ε h
  simp only [missed,h,sub_self,zero_mul]

theorem Modulus.angle (hf : Modulus f L) (e d : Direction) :
    ‖f e - f d‖ ≤ L * arccos (dot e d) := (hf.2 _ _).trans
  (mul_le_mul_of_nonneg_left (Fisher.Weighted.chord_le_angle _ _) hf.1)

theorem drift_integrable (hb : First b) (hf : Modulus f L) (e : Direction) :
    Integrable (fun σ => b (dot e σ) * (f e - f σ)) surface := by
  refine ((hb.moment e).mul_const L).mono'
    (((b.measurable.comp (measurable_dot e)).mul
      (measurable_const.sub f.continuous.measurable)).aestronglyMeasurable) ?_
  filter_upwards with σ
  rw [norm_mul,Real.norm_of_nonneg (b.nonneg _),mul_assoc,mul_comm (arccos _)]
  exact mul_le_mul_of_nonneg_left (hf.angle _ _) (b.nonneg _)

theorem drift_tail (hb : First b) (hf : Modulus f L) (ε : ℝ) (e : Direction) :
    ‖drift b f e - drift (angleCut b ε) f e‖ ≤ tail b ε * L := by
  rw [drift,drift,← integral_sub (drift_integrable hb hf e)
    (drift_integrable (hb.cut ε) hf e),← tail_eq _ _ e,← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono ((drift_integrable hb hf e).sub
      (drift_integrable (hb.cut ε) hf e)).norm ((missed_integrable hb ε e).mul_const L)
        fun σ => ?_)
  rw [← sub_mul,norm_mul,Real.norm_of_nonneg (sub_nonneg.mpr (angleCut_le _ _ _)),
    missed,mul_assoc,mul_comm (arccos _)]
  exact mul_le_mul_of_nonneg_left (hf.angle _ _) (sub_nonneg.mpr (angleCut_le _ _ _))

end ParticleFI
end FengWangKac.Boltzmann
