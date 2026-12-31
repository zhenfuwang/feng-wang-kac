import FengWangKac.BoltzmannHSUGap

/-! # Testing the difference of two solutions on its positive side -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann.HSU
open HardRelaxation

variable {f g : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {C c a A B E T t s x y z d δ ε K D L M R r η : ℝ} {n : ℕ}
variable {v w : Velocity} {p : Pair} {σ e : Direction}

theorem upper_product {f g : Velocity → ℝ} (hf : Finite f) (hg : Finite g) (v w : Velocity) :
    f v * f w - g v * g w ≤ gap f g v * f w + f v * gap f g w := by
  by_cases hv : 0 < f v - g v
  · have he : gap f g v = f v - g v := max_eq_left hv.le
    rw [he]
    have hw : f w - g w ≤ gap f g w := le_max_left _ _
    have hh := (mul_le_mul_of_nonneg_left hw (hg.pos v)).trans
      (mul_le_mul_of_nonneg_right (sub_pos.mp hv).le (gap_pos f g w))
    linarith only [hh]
  have hw : f w - g w ≤ gap f g w := le_max_left _ _
  linarith only [mul_le_mul_of_nonneg_right (sub_nonpos.mp (not_lt.mp hv)) (hg.pos w),
    mul_le_mul_of_nonneg_left hw (hf.pos v),mul_nonneg (gap_pos f g v) (hf.pos w)]

theorem upper_gain (hf : Finite f) (hg : Finite g) (e : Event) (v : Velocity) :
    side f g v * (flat f f e - flat g g e) ≤
      flat (gap f g) f e + flat f (gap f g) e := by
  unfold side active
  split_ifs
  · rw [one_mul]
    unfold flat price product
    rw [← mul_sub,← mul_add]
    exact mul_le_mul_of_nonneg_left (upper_product hf hg _ _) (speed_nonneg _)
  rw [zero_mul]
  exact add_nonneg ((hf.gap hg).price_pos hf _) (hf.price_pos (hf.gap hg) _)

theorem upper_loss (hf : Finite f) (hg : Finite g) (e : Event) :
    flat (gap f g) f e - flat f (gap g f) e ≤
      side f g (before e).1 * (flat f f e - flat g g e) := by
  let x := (before e).1
  let y := (before e).2
  by_cases hp : 0 < f x - g x
  · have he : side f g x = 1 := if_pos hp
    have he' : gap f g x = f x - g x := max_eq_left hp.le
    rw [he,one_mul]
    unfold flat price product
    rw [← mul_sub,← mul_sub,he']
    apply mul_le_mul_of_nonneg_left _ (speed_nonneg _)
    have hw : g y - f y ≤ gap g f y := le_max_left _ _
    have hh := (mul_le_mul_of_nonneg_left hw (hg.pos x)).trans
      (mul_le_mul_of_nonneg_right (sub_pos.mp hp).le (gap_pos g f y))
    change (f x - g x) * f y - f x * gap g f y ≤ f x * f y - g x * g y
    linarith only [hh]
  have he : side f g x = 0 := if_neg hp
  have he' : gap f g x = 0 := max_eq_right (not_lt.mp hp)
  have hz : flat (gap f g) f e = 0 := by unfold flat price product; rw [he',zero_mul,mul_zero]
  rw [hz,he,zero_mul]
  exact sub_le_self _ (hf.price_pos (hg.gap hf) _)

def trim (R : ℝ) (v : Velocity) := min R (weight v)
def detector (R : ℝ) (f g : Velocity → ℝ) (v : Velocity) := trim R v * side f g v

theorem trim_pos (hR : 0 ≤ R) (v : Velocity) : 0 ≤ trim R v := le_min hR (weight_pos v).le
theorem trim_meas (R : ℝ) : Measurable (trim R) := measurable_const.min weight_meas
theorem trim_bound (hR : 0 ≤ R) (v : Velocity) : ‖trim R v‖ ≤ R := by
  rw [Real.norm_of_nonneg (trim_pos hR v)]
  exact min_le_left _ _

theorem detector_meas (hf : Measurable f) (hg : Measurable g) (R : ℝ) :
    Measurable (detector R f g) :=
  (trim_meas R).mul (active_meas.comp (hf.sub hg))

theorem detector_bound (hR : 0 ≤ R) (f g : Velocity → ℝ) (v : Velocity) :
    ‖detector R f g v‖ ≤ R := by
  rw [detector,side,norm_mul,Real.norm_of_nonneg (active_bounds _).1]
  exact (mul_le_of_le_one_right (norm_nonneg _) (active_bounds _).2).trans (trim_bound hR _)

def landed (R : ℝ) (f g : Velocity → ℝ) (e : Event) := trim R (after e).1 * flat f g e
def held (R : ℝ) (f g : Velocity → ℝ) (e : Event) := trim R (before e).1 * flat f g e

theorem landed_int (hR : 0 ≤ R) (hf : Finite f) (hg : Finite g) :
    Integrable (landed R f g) events :=
  (hf.flat_int hg).bdd_mul
    ((trim_meas R).comp continuous_outgoing.measurable.fst).aestronglyMeasurable
    ⟨R,fun _ => trim_bound hR _⟩

theorem held_int (hR : 0 ≤ R) (hf : Finite f) (hg : Finite g) :
    Integrable (held R f g) events :=
  (kernel_test (hf.flat_int hg) (trim_meas R) (trim_bound hR)).1

theorem upper_flux (hR : 0 ≤ R) (hf : Finite f) (hg : Finite g) (e : Event) :
    detector R f g (before e).1 * flux f e - detector R f g (before e).1 * flux g e ≤
      ((landed R (gap f g) f (reversal e) + landed R f (gap f g) (reversal e)) -
        held R (gap f g) f e) + held R f (gap g f) e := by
  have hx := mul_le_mul_of_nonneg_left (upper_gain hf hg (reversal e) (before e).1)
    (trim_pos hR (before e).1)
  have hy := mul_le_mul_of_nonneg_left (upper_loss hf hg e) (trim_pos hR (before e).1)
  rw [flux_io,flux_io,detector]
  simp only [landed,held,after_reverse]
  linarith only [hx,hy]

def reading (R : ℝ) (f g : Velocity → ℝ) (v : Velocity) :=
  detector R f g v * (Q sphereRate f f v - Q sphereRate g g v)

theorem reading_int (hR : 0 ≤ R) (hf : Finite f) (hg : Finite g) :
    Integrable (reading R f g) :=
  (hf.q_int.sub hg.q_int).bdd_mul
    (detector_meas hf.meas hg.meas R).aestronglyMeasurable ⟨R,detector_bound hR f g⟩

theorem reading_eq (hR : 0 ≤ R) (hf : Finite f) (hg : Finite g) :
    (∫ v, reading R f g v) = (4*π)⁻¹ * ∫ e,
      detector R f g (before e).1 * flux f e - detector R f g (before e).1 * flux g e ∂events := by
  have hm := detector_meas hf.meas hg.meas R
  have hb := detector_bound hR f g
  have hi := hf.q_int.bdd_mul hm.aestronglyMeasurable ⟨R,hb⟩
  have hj := hg.q_int.bdd_mul hm.aestronglyMeasurable ⟨R,hb⟩
  simp only [reading,mul_sub]
  rw [integral_sub hi hj,hf.q_test hm hb,hg.q_test hm hb,← mul_sub,
    integral_sub (kernel_test hf.flux_int hm hb).1 (kernel_test hg.flux_int hm hb).1]

def receipt (R : ℝ) (f g : Velocity → ℝ) (e : Event) :=
  ((landed R (gap f g) f e + landed R f (gap f g) (exchange e)) -
    held R (gap f g) f e) + held R f (gap g f) e

theorem receipt_int (hR : 0 ≤ R) (hf : Finite f) (hg : Finite g) :
    Integrable (receipt R f g) events :=
  ((((landed_int hR (hf.gap hg) hf).add
    (exchange_preserving.integrable_comp_of_integrable (landed_int hR hf (hf.gap hg)))).sub
      (held_int hR (hf.gap hg) hf)).add (held_int hR hf (hg.gap hf)))

theorem reading_test (hR : 0 ≤ R) (hf : Finite f) (hg : Finite g) :
    (∫ v, reading R f g v) ≤ (4*π)⁻¹ * ∫ e, receipt R f g e ∂events := by
  have hm := detector_meas hf.meas hg.meas R
  have hb := detector_bound hR f g
  have hp := (kernel_test hf.flux_int hm hb).1.sub (kernel_test hg.flux_int hm hb).1
  let J := landed R (gap f g) f
  let H := landed R f (gap f g)
  have hi : Integrable J events := landed_int hR (hf.gap hg) hf
  have hj : Integrable H events := landed_int hR hf (hf.gap hg)
  have h₁ : Integrable (fun e => J (reversal e)) events :=
    reversal_preserving.integrable_comp_of_integrable hi
  have h₂ : Integrable (fun e => H (reversal e)) events :=
    reversal_preserving.integrable_comp_of_integrable hj
  have h₃ : Integrable (fun e => H (exchange e)) events :=
    exchange_preserving.integrable_comp_of_integrable hj
  have h₄ := held_int hR (hf.gap hg) hf
  have h₅ := held_int hR hf (hg.gap hf)
  rw [reading_eq hR hf hg]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (integral_mono hp (((h₁.add'' h₂).sub h₄).add h₅) (upper_flux hR hf hg)).trans_eq ?_
  change (∫ e, ((J (reversal e) + H (reversal e)) - held R (gap f g) f e) +
    held R f (gap g f) e ∂events) =
    ∫ e, ((J e + H (exchange e)) - held R (gap f g) f e) + held R f (gap g f) e ∂events
  have hx : Integrable (fun e => J (reversal e) + H (reversal e) - held R (gap f g) f e)
      events := (h₁.add h₂).sub h₄
  have hy : Integrable (fun e => J e + H (exchange e) - held R (gap f g) f e)
      events := (hi.add h₃).sub h₄
  rw [integral_add hx h₅,integral_add hy h₅,
    integral_sub (h₁.add'' h₂) h₄,integral_sub (hi.add'' h₃) h₄,
    integral_add h₁ h₂,integral_add hi h₃,reversal_preserving.integral_comp' J,
    reversal_preserving.integral_comp' H,exchange_preserving.integral_comp' H]

end FengWangKac.Boltzmann.HSU
