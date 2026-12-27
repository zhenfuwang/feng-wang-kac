import FengWangKac.BoltzmannCorrectionTail

/-! # Gaussian control of the full hard-potential collision operator -/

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

theorem pair_generator_meas (W : Rate) (hm : Measurable f) :
    Measurable (W.pair.generator (product f f)) := by
  have hg : Measurable (product f f) := (hm.comp measurable_fst).mul (hm.comp measurable_snd)
  exact (W.measurable.mul ((hg.comp W.pair.measurable_target).sub
    (hg.comp measurable_fst))).stronglyMeasurable.integral_prod_right'.measurable

theorem below_generator (W : Rate) (K : ℝ) (g : Pair → ℝ) (p : Pair) :
    (W.below K).pair.generator g p =
      if energy p ≤ K then W.pair.generator g p else 0 := by
  simp only [Jump.generator,Jump.move,Rate.pair_target,after]
  change (∫ σ, W.below K (p,σ) * (g (outgoing p σ) - g p) ∂surface) =
    if energy p ≤ K then (∫ σ, W (p,σ) * (g (outgoing p σ) - g p) ∂surface) else 0
  by_cases h : energy p ≤ K <;> simp [Rate.below_eq,before,h]

def hardScale (b : Angular) (a : ℝ) := (1+4/a) * b.mass

theorem hardScale_pos (hb : b.Cutoff) (ha : 0 < a) : 0 < hardScale b a :=
  mul_pos (by positivity) hb.mass_pos

theorem hardBound_decay (hb : b.Cutoff) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (ha : 0 < a) (p : Pair) :
    hardBound b γ (energy p) * pairBell a p ≤ hardScale b a * pairBell (a/2) p := by
  have hp := energy_nonneg p
  have ht : (√(2*energy p))^γ ≤ 1 + 2*energy p := by
    refine (Real.rpow_le_rpow (sqrt_nonneg _) (show √(2*energy p) ≤ 1 + 2*energy p
      from (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩)) hγ.le).trans ?_
    exact Real.rpow_le_self_of_one_le (by linarith) hγ'
  have he : 1 + 2*energy p ≤ (1+4/a) * exp (a/2*energy p) := by
    rw [add_mul,one_mul]
    refine add_le_add (Real.one_le_exp (by positivity)) ?_
    simpa only [show a/4 * (2*energy p) = a/2 * energy p by ring]
      using linear_tilt ha (2*energy p)
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (ht.trans he) hb.mass_pos.le) (exp_pos _).le).trans_eq ?_
  rw [hardScale,pairBell,mul_right_comm _ (exp _),mul_assoc,← Real.exp_add]
  ring_nf

namespace TwoGaussians

theorem hard_generator (h : TwoGaussians f c C a A) (hf : PositiveDensity f)
    (hb : b.Cutoff) (hγ : 0 < γ) (hγ' : γ ≤ 1) (p : Pair) :
    ‖(full b γ).pair.generator (product f f) p‖ ≤ hardScale b a * C^2 * pairBell (a/2) p := by
  have he := h.pair_generator hf (hard_bounded hb hγ (energy p)) p
  rw [below_generator,if_pos le_rfl] at he
  refine he.trans ?_
  rw [mul_left_comm, mul_right_comm (hardScale b a),mul_comm _ (C^2)]
  exact mul_le_mul_of_nonneg_left (hardBound_decay hb hγ hγ' h.decay p) (sq_nonneg _)

theorem hard_integrand (h : TwoGaussians f c C a A) (hf : PositiveDensity f)
    (hb : b.Cutoff) (hγ : 0 < γ) (hγ' : γ ≤ 1) (v w : Velocity) :
    ‖(full b γ).pair.generator (product f f) (v,w)‖ ≤
      hardScale b a * C^2 * exp (-(a/2) * ‖w‖^2) := by
  refine (h.hard_generator hf hb hγ hγ' _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hardScale_pos hb h.decay).le (sq_nonneg _))
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (le_add_of_nonneg_left (sq_nonneg ‖v‖)) (neg_nonpos.mpr (half_pos h.decay).le))

theorem hard_collision (h : TwoGaussians f c C a A) (hf : PositiveDensity f)
    (hb : b.Cutoff) (hγ : 0 < γ) (hγ' : γ ≤ 1) (v : Velocity) :
    |Q (full b γ) f f v| ≤ collisionBound C (a/2) (hardScale b a) := by
  rw [← Real.norm_eq_abs,Q,collisionBound,← integral_const_mul]
  exact norm_integral_le_of_norm_le
    ((gaussian_integrable_velocity (half_pos h.decay)).const_mul _)
    (ae_of_all _ (h.hard_integrand hf hb hγ hγ' v))

theorem hard_slice (h : TwoGaussians f c C a A) (hf : PositiveDensity f)
    (hm : Measurable f) (hb : b.Cutoff) (hγ : 0 < γ) (hγ' : γ ≤ 1) (v : Velocity) :
    Integrable (fun w => (full b γ).pair.generator (product f f) (v,w)) :=
  ((gaussian_integrable_velocity (half_pos h.decay)).const_mul _).mono'
    (((pair_generator_meas _ hm).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    (ae_of_all _ (h.hard_integrand hf hb hγ hγ' v))

end TwoGaussians
end FengWangKac.Boltzmann
