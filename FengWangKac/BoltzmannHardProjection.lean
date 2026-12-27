import FengWangKac.BoltzmannHardReference

/-! # The high-energy error in the first projection -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B : ℝ → ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {X Y : ℝ → State n} {C' a' : ℝ}
variable {p : Pair} {z : Event}

namespace TwoGaussians

theorem below_slice (h : TwoGaussians f c C a A) (hf : PositiveDensity f)
    (hm : Measurable f) (hb : b.Cutoff) (hγ : 0 < γ) (hγ' : γ ≤ 1) (K : ℝ) (v : Velocity) :
    Integrable (fun w => ((full b γ).below K).pair.generator (product f f) (v,w)) := by
  refine (h.hard_slice hf hm hb hγ hγ' v).norm.mono'
    (((pair_generator_meas _ hm).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    ?_
  filter_upwards with w
  rw [below_generator]
  split
  · exact le_rfl
  rw [norm_zero]
  exact norm_nonneg _

theorem hard_projection (h : TwoGaussians f c C a A) (hf : PositiveDensity f)
    (hm : Measurable f) (hb : b.Cutoff) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (hR : 1 ≤ R) (v : Velocity) :
    projection ((full b γ).below (2*R^2)) f v - projection (full b γ) f v ≤
      2 * b.mass * (energyWindow R v + (4/a) * windowError C a R) := by
  have hi := h.below_slice hf hm hb hγ hγ' (2*R^2) v
  have hj := h.hard_slice hf hm hb hγ hγ' v
  obtain ⟨hw,ht⟩ := h.window_moment hf R
  have hv := hf.integrable.mul_const (energyWindow R v)
  have he := integral_mono (hi.sub hj) ((hv.add'' hw).const_mul (2*b.mass*f v))
    (hard_pair_loss hf hb hγ hγ' hR v)
  rw [projection_eq hf,projection_eq hf,← sub_div,div_le_iff₀ (hf.pos v),Q,Q]
  simp only [Pi.sub_apply] at he
  rw [integral_sub hi hj,integral_const_mul,integral_add hv hw,integral_mul_const,
    hf.mass,one_mul] at he
  refine he.trans ?_
  rw [mul_right_comm (2*b.mass) _ (f v)]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl ht)
    (mul_nonneg (mul_nonneg (by norm_num) hb.mass_pos.le) (hf.pos v).le)

theorem hard_projection_bound (h : TwoGaussians f c C a A) (hf : PositiveDensity f)
    (hb : b.Cutoff) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    {v : Velocity} (hv : ‖v‖ ≤ M) :
    |projection (full b γ) f v| ≤
      collisionBound C (a/2) (hardScale b a) / gaussianFloor c A M := by
  rw [projection_eq hf,abs_div,abs_of_pos (hf.pos v)]
  have he := h.hard_collision hf hb hγ hγ' v
  exact (div_le_div_of_nonneg_right he (hf.pos v).le).trans
    (div_le_div_of_nonneg_left ((abs_nonneg _).trans he) (h.floor_pos M) (h.local_floor hv))

end TwoGaussians

theorem measurable_projection (hf : PositiveDensity f) (hm : Measurable f) (W : Rate) :
    Measurable (projection W f) := by
  simp_rw [funext (projection_eq hf W)]
  exact (pair_generator_meas W hm).stronglyMeasurable.integral_prod_right'.measurable.div hm

end FengWangKac.Boltzmann
