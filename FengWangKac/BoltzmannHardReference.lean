import FengWangKac.BoltzmannHardOperator
import FengWangKac.BoltzmannHighFrequency

/-! # Time reference and the pointwise loss estimate for the hard-potential equation -/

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

theorem GaussianCurve.slice (h : GaussianCurve u T c C a A) (t : ℝ) :
    Measurable (u t) :=
  h.measurable.comp (measurable_const.prodMk measurable_id)

theorem GaussianCurve.hard_reference (h : GaussianCurve u T c C a A)
    (hb : b.Cutoff) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (hs : SolvesCutoff (full b γ) u T) (R : ℝ) :
    TimeReference u (fun t => Q (full b γ) (u t) (u t)) 0 T R (gaussianFloor c A R)
      (max C (collisionBound C (a/2) (hardScale b a))) := by
  have h₀ := h.bounds 0 (left_mem_Icc.mpr h.time)
  refine ⟨h.time,h₀.floor_pos R,?_,h.density,h.measurable,measurable_Q _ h.measurable,
    fun t ht v hv => ⟨(h.bounds t ht).local_floor hv,
      ((h.bounds t ht).upper_const v).trans (le_max_left _ _)⟩,
    fun t ht v _ => ((h.bounds t ht).hard_collision (h.density t ht) hb hγ hγ' v).trans
      (le_max_right _ _),hs.mono fun _ hv _ => hv⟩
  have hc : c ≤ C := by simpa [bell] using (h₀.lower 0).trans (h₀.upper 0)
  exact (mul_le_of_le_one_right h₀.lower_pos.le
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr h₀.exponent.le) (sq_nonneg _)))).trans (hc.trans (le_max_left _ _))

theorem pair_loss_nonneg (hf : ∀ v, 0 ≤ f v)
    (hi : Integrable (fun σ => W (p,σ)) surface) :
    -W.pair.generator (product f f) p ≤ W.pair.frequency p * product f f p := by
  have hp (q : Pair) : 0 ≤ product f f q := mul_nonneg (hf _) (hf _)
  by_cases hm : Integrable (fun σ => W.pair.rate (p,σ) *
      W.pair.move (product f f) (p,σ)) surface
  · rw [Jump.generator,← integral_neg,Jump.frequency,← integral_mul_const]
    refine integral_mono hm.neg (hi.mul_const _) ?_
    intro σ
    dsimp only [Jump.move]
    rw [← mul_neg,neg_sub]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (hp _)) (W.nonneg _)
  rw [Jump.generator,integral_undef hm,neg_zero]
  exact mul_nonneg (W.pair.frequency_nonneg _) (hp p)

theorem pair_loss (hf : PositiveDensity f)
    (hi : Integrable (fun σ => W (p,σ)) surface) :
    -W.pair.generator (product f f) p ≤ W.pair.frequency p * product f f p :=
  pair_loss_nonneg (fun v => (hf.pos v).le) hi

theorem hard_pair_loss (hf : PositiveDensity f) (hb : b.Cutoff)
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hR : 1 ≤ R) (v w : Velocity) :
    ((full b γ).below (2*R^2)).pair.generator (product f f) (v,w) -
    (full b γ).pair.generator (product f f) (v,w) ≤
      2 * b.mass * f v * (f w * energyWindow R v + f w * energyWindow R w) := by
  have hv := (hf.pos v).le
  have hw := (hf.pos w).le
  have hm := hb.mass_pos.le
  rw [below_generator]
  split
  · rw [sub_self]
    have h₁ := window_nonneg R v
    have h₂ := window_nonneg R w
    positivity
  next he =>
    rw [zero_sub]
    refine (pair_loss (W := full b γ) hf (hard_integrable hb hγ (v,w))).trans ?_
    rw [hard_frequency b hγ]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (high_speed hγ hγ' hR (lt_of_not_ge he)) hm) (product_pos hf _).le).trans_eq ?_
    dsimp [product]
    ring

end FengWangKac.Boltzmann
