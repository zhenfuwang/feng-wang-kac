import FengWangKac.BoltzmannHSEStrip

/-! # Hard-sphere collision estimates in an upper Gaussian cone

The total frequency is allowed to grow in the tagged velocity. The multiplier
in the estimates only uses an integrable velocity weight on the partner.
Neither a mass normalization nor a lower bound is used.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann.HSE
open HardRelaxation

variable {u u' : ℝ → Velocity → ℝ} {f g : Velocity → ℝ}
variable {c C a A c' C' a' A' K E T S t r D δ : ℝ} {v w : Velocity}

open LongTime

structure Band (f : Velocity → ℝ) (C a : ℝ) : Prop where
  measurable : Measurable f
  nonneg : ∀ v, 0 ≤ f v
  upper : ∀ v, f v ≤ bell C a v
  decay : 0 < a

def budget (C a : ℝ) := ∫ w, linearEnergy w * bell C a w

theorem budget_nonneg (hC : 0 ≤ C) (a : ℝ) : 0 ≤ budget C a :=
  integral_nonneg fun w => mul_nonneg (linearEnergy_pos w).le (mul_nonneg hC (exp_pos _).le)

theorem budget_le (hC : 0 ≤ C') (h : C ≤ C') (h' : a' ≤ a)
    (ha : 0 < a') : budget C a ≤ budget C' a' :=
  integral_mono (energy_bell (ha.trans_le h') _) (energy_bell ha _)
    fun w => mul_le_mul_of_nonneg_left (bell_order hC h h' w) (linearEnergy_pos _).le

namespace Band

theorem bell_nonneg (h : Band f C a) (v : Velocity) : 0 ≤ bell C a v :=
  (h.nonneg v).trans (h.upper v)

theorem pair (h : Band f C a) (p : Pair) :
    ‖product f f p‖ ≤ product (bell C a) (bell C a) p := by
  rw [product,Real.norm_of_nonneg (mul_nonneg (h.nonneg _) (h.nonneg _))]
  exact mul_le_mul (h.upper _) (h.upper _) (h.nonneg _) (h.bell_nonneg _)

theorem pair_diff (h : Band f C a) (hg : Band g C a)
    (hd : ∀ v, |f v - g v| ≤ δ * bell C a v) (p : Pair) :
    ‖product f f p - product g g p‖ ≤ (2*δ) * product (bell C a) (bell C a) p := by
  have he : product f f p - product g g p =
      (f p.1 - g p.1) * f p.2 + g p.1 * (f p.2 - g p.2) := by unfold product; ring
  rw [he,Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (h.nonneg _),abs_of_nonneg (hg.nonneg _)]
  refine (add_le_add
    (mul_le_mul (hd _) (h.upper _) (h.nonneg _) ((abs_nonneg _).trans (hd _)))
    (mul_le_mul (hg.upper _) (hd _) (abs_nonneg _) (h.bell_nonneg _))).trans_eq ?_
  unfold product
  ring

end Band

variable {F : Pair → ℝ} {p : Pair}

theorem move_bound (h : ∀ p, ‖F p‖ ≤ K * product (bell C a) (bell C a) p)
    (p : Pair) (σ : Direction) :
    ‖sphereRate.pair.move F (p,σ)‖ ≤ (2*K) * product (bell C a) (bell C a) p := by
  rw [Jump.move,Rate.pair_target]
  refine (norm_sub_le _ _).trans ((add_le_add (h _) (h _)).trans_eq ?_)
  simp only [after,bell_product,pairBell,energy_outgoing]
  ring

theorem angle_cost (h : ∀ p, ‖F p‖ ≤ K * product (bell C a) (bell C a) p)
    (p : Pair) (σ : Direction) :
    ‖sphereRate.pair.rate (p,σ) * sphereRate.pair.move F (p,σ)‖ ≤
      sphereRate (p,σ) * ((2*K) * product (bell C a) (bell C a) p) := by
  rw [norm_mul,Real.norm_of_nonneg (sphereRate.pair.nonneg _)]
  exact mul_le_mul_of_nonneg_left (move_bound h p σ) (sphereRate.nonneg _)

theorem angle_integrable (hm : Measurable F)
    (h : ∀ p, ‖F p‖ ≤ K * product (bell C a) (bell C a) p) (p : Pair) :
    Integrable (fun σ => sphereRate.pair.rate (p,σ) * sphereRate.pair.move F (p,σ)) surface := by
  have hi : Measurable (fun σ : Direction => (p,σ)) := measurable_const.prodMk measurable_id
  have hz : Measurable (sphereRate.pair.move F) :=
    (hm.comp sphereRate.pair.measurable_target).sub (hm.comp measurable_fst)
  exact ((hard_integrable hardSphere_cutoff zero_lt_one p).mul_const _).mono'
    ((sphereRate.pair.measurable.mul hz).comp hi).aestronglyMeasurable (ae_of_all _ (angle_cost h p))

theorem generator_bound (h : ∀ p, ‖F p‖ ≤ K * product (bell C a) (bell C a) p)
    (v w : Velocity) :
    ‖sphereRate.pair.generator F (v,w)‖ ≤
      ((2*K)*linearEnergy v*bell C a v) * (linearEnergy w*bell C a w) := by
  have hi := hard_integrable hardSphere_cutoff zero_lt_one (v,w)
  apply (norm_integral_le_of_norm_le (hi.mul_const _) (ae_of_all _ (angle_cost h (v,w)))).trans
  rw [integral_mul_const]
  have he : (∫ σ, sphereRate ((v,w),σ) ∂surface) = speed (v,w) := by
    change sphereRate.pair.frequency _ = _
    rw [sphereRate,hard_frequency _ zero_lt_one,Real.rpow_one,hardSphere_mass,mul_one]
  rw [he]
  have hp : 0 ≤ (2*K)*product (bell C a) (bell C a) (v,w) :=
    (norm_nonneg _).trans (move_bound h (v,w) pole)
  refine (mul_le_mul_of_nonneg_right ((speed_pair _).trans (pairSize_mul _ _)) hp).trans_eq ?_
  unfold product
  ring

theorem operator_bound (ha : 0 < a)
    (h : ∀ p, ‖F p‖ ≤ K * product (bell C a) (bell C a) p) (v : Velocity) :
    ‖∫ w, sphereRate.pair.generator F (v,w)‖ ≤
      (2*K)*budget C a*linearEnergy v*bell C a v := by
  refine (norm_integral_le_of_norm_le ((energy_bell ha C).const_mul _)
    (ae_of_all _ (generator_bound h v))).trans_eq ?_
  rw [integral_const_mul,budget]
  ring

namespace Band

theorem angle (h : Band f C a) (p : Pair) :
    Integrable (fun σ => sphereRate.pair.rate (p,σ) *
      sphereRate.pair.move (product f f) (p,σ)) surface := by
  exact angle_integrable (K := 1) (C := C) (a := a)
    ((h.measurable.comp measurable_fst).mul (h.measurable.comp measurable_snd))
    (fun p => by rw [one_mul]; exact h.pair p) p

theorem generator (h : Band f C a) (v : Velocity) :
    Integrable (fun w => sphereRate.pair.generator (product f f) (v,w)) := by
  refine ((energy_bell h.decay C).const_mul (2*1*linearEnergy v*bell C a v)).mono'
    (((pair_generator_meas _ h.measurable).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable) ?_
  exact ae_of_all _ (generator_bound (K := 1) (C := C) (a := a)
    (fun p => by rw [one_mul]; exact h.pair p) v)

theorem collision (h : Band f C a) (v : Velocity) :
    |Q sphereRate f f v| ≤ 2 * budget C a * linearEnergy v * bell C a v := by
  rw [← Real.norm_eq_abs,Q]
  simpa only [mul_one] using operator_bound (K := 1) h.decay (C := C)
    (fun p => by rw [one_mul]; exact h.pair p) v

theorem difference (h : Band f C a) (hg : Band g C a)
    (hd : ∀ v, |f v - g v| ≤ δ * bell C a v) (v : Velocity) :
    |Q sphereRate f f v - Q sphereRate g g v| ≤
      (4*δ) * budget C a * linearEnergy v * bell C a v := by
  rw [← Real.norm_eq_abs,Q,Q,← integral_sub (h.generator v) (hg.generator v)]
  have he (w : Velocity) :
      sphereRate.pair.generator (product f f) (v,w) -
      sphereRate.pair.generator (product g g) (v,w) =
      sphereRate.pair.generator (product f f - product g g) (v,w) := by
    rw [Jump.generator,Jump.generator,Jump.generator,← integral_sub (h.angle _) (hg.angle _)]
    apply integral_congr_ae
    filter_upwards with σ
    simp only [Jump.move,Pi.sub_apply]
    ring
  simp_rw [he]
  refine (operator_bound h.decay (F := product f f - product g g)
    (h.pair_diff hg hd) v).trans_eq ?_
  ring

theorem loss (h : Band f C a) (v : Velocity) :
    -Q sphereRate f f v ≤ (budget C a * linearEnergy v) * f v := by
  rw [Q,← integral_neg]
  let B := linearEnergy v * f v
  refine (integral_mono (h.generator v).neg ((energy_bell h.decay C).const_mul B)
    (fun w => ?_)).trans_eq ?_
  · have hp := pair_loss_nonneg (W := sphereRate) h.nonneg
      (hard_integrable hardSphere_cutoff zero_lt_one (v,w))
    rw [sphereRate,hard_frequency _ zero_lt_one,Real.rpow_one,hardSphere_mass,mul_one] at hp
    refine hp.trans ?_
    change speed (v,w) * (f v * f w) ≤ B * (linearEnergy w * bell C a w)
    refine (mul_le_mul ((speed_pair _).trans (pairSize_mul _ _))
      (mul_le_mul_of_nonneg_left (h.upper w) (h.nonneg v))
      (mul_nonneg (h.nonneg v) (h.nonneg w))
      (mul_nonneg (linearEnergy_pos _).le (linearEnergy_pos _).le)).trans_eq ?_
    unfold B
    ring
  · rw [integral_const_mul,budget]
    unfold B
    ring

end Band

end FengWangKac.Boltzmann.HSE
