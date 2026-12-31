import FengWangKac.BoltzmannHSUTest

/-! # A weighted one-sided stability estimate with a vanishing truncation error -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann.HSU
open HardRelaxation

variable {f g : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {C c a A B E T t s x y z d δ ε K D L M R r η : ℝ} {n : ℕ}
variable {v w : Velocity} {p : Pair} {σ e : Direction}

theorem trim_error (hR : 0 < R) (v : Velocity) :
    weight v - trim R v ≤ R⁻¹ * (weight v)^2 := by
  unfold trim
  rcases le_total R (weight v) with h|h
  · rw [min_eq_left h,inv_mul_eq_div,le_div_iff₀ hR]
    linarith only [mul_le_mul_of_nonneg_right h (weight_pos v).le,sq_nonneg R]
  rw [min_eq_right h,sub_self]
  positivity

theorem trim_surplus (hR : 0 < R) (e : Event) :
    trim R (after e).1 + trim R (after e).2 - trim R (before e).1 ≤
      weight (before e).2 + R⁻¹ * (weight (before e).1)^2 := by
  have he : weight (after e).1 + weight (after e).2 =
      weight (before e).1 + weight (before e).2 := by
    have h : energy (after e) = energy (before e) := energy_outgoing _ _
    unfold weight
    unfold energy at h
    linarith only [h]
  have ht (v) : trim R v ≤ weight v := min_le_right _ _
  linarith only [ht (after e).1,ht (after e).2,he,trim_error hR (before e).1]

theorem flat_flip (f g : Velocity → ℝ) (e : Event) :
    flat f g (exchange e) = flat g f e := by
  rw [flat,flat,before_exchange,price,speed_swap]
  unfold product
  rw [mul_comm (f _)]
  rfl

theorem receipt_eq (R : ℝ) (f g : Velocity → ℝ) (e : Event) :
    receipt R f g e =
      (trim R (after e).1 + trim R (after e).2 - trim R (before e).1) * flat (gap f g) f e +
      trim R (before e).1 * flat f (gap g f) e := by
  simp only [receipt,landed,held,flat_flip,after_exchange,Prod.fst_swap]
  ring

theorem receipt_le (hR : 0 < R) (hf : Finite f) (hg : Finite g) (e : Event) :
    receipt R f g e ≤
      (flat (heavy f) (gap f g) (exchange e) + R⁻¹ * flat (heavy (heavy f)) f e) +
        flat (heavy f) (gap g f) e := by
  have hp : 0 ≤ flat (gap f g) f e := (hf.gap hg).price_pos hf _
  have hq : 0 ≤ flat f (gap g f) e := hf.price_pos (hg.gap hf) _
  have h : flat (gap f g) f e ≤ flat f f e :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hf.gap_le hg _) (hf.pos _))
      (speed_nonneg _)
  rw [receipt_eq,flat_flip]
  apply add_le_add
  · refine (mul_le_mul_of_nonneg_right (trim_surplus hR e) hp).trans ?_
    rw [add_mul]
    apply add_le_add
    · apply le_of_eq
      unfold flat heavy price product
      ring
    refine (mul_le_mul_of_nonneg_left h (by positivity :
      0 ≤ R⁻¹ * (weight (before e).1)^2)).trans_eq ?_
    unfold flat heavy price product
    ring
  refine (mul_le_mul_of_nonneg_right (min_le_right R (weight (before e).1)) hq).trans_eq ?_
  unfold flat heavy price product
  ring

theorem reading_prices (hR : 0 < R) (hf : Finite f) (hg : Finite g)
    (hi : Finite (heavy f)) (hj : Finite (heavy (heavy f))) :
    (∫ v, reading R f g v) ≤
      ((∫ p, price (heavy f) (gap f g) p) + R⁻¹ * ∫ p, price (heavy (heavy f)) f p) +
      ∫ p, price (heavy f) (gap g f) p := by
  have hx : Integrable (fun e => flat (heavy f) (gap f g) (exchange e)) events :=
    exchange_preserving.integrable_comp_of_integrable (hi.flat_int (hf.gap hg))
  have hy := (hj.flat_int hf).const_mul R⁻¹
  have hz := hi.flat_int (hg.gap hf)
  apply (reading_test hR.le hf hg).trans
  have hu := integral_mono (receipt_int hR.le hf hg) ((hx.add'' hy).add'' hz)
    (receipt_le hR hf hg)
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (4*π)⁻¹)).trans_eq ?_
  rw [integral_add (hx.add'' hy) hz,integral_add hx hy,integral_const_mul,
    exchange_preserving.integral_comp',hi.flat_eq (hf.gap hg),hj.flat_eq hf,hi.flat_eq (hg.gap hf)]
  field_simp

theorem reading_bound (hR : 0 < R) (hf : Finite f) (hg : Finite g) (hk : KineticBound f E)
    (hl : KineticBound g E) (he : E ≤ HSE.kineticEnergy f) (hu : TwoGaussians f c C a A) :
    (∫ v, reading R f g v) ≤
      2 * budget C a * gapCost f g + R⁻¹ * (budget C a * (1+E)) := by
  have hi := heavy_finite hu hf.meas
  have hj := heavy_twice hu hf.meas
  have hB := budget_bound hu hf.meas
  have hp := budget_pos hu.upper_pos hu.decay
  have h₁ : (∫ p, price (heavy f) (gap f g) p) ≤ budget C a * gapCost f g :=
    (integral_transport hi (hf.gap hg) (heavy_gap_int hf hg hk)).trans
      (mul_le_mul_of_nonneg_right hB.1 (gapCost_pos _ _))
  have h₂ : (∫ p, price (heavy f) (gap g f) p) ≤ budget C a * gapCost f g :=
    (integral_transport hi (hg.gap hf) (heavy_gap_int hg hf hl)).trans
      (mul_le_mul hB.1 (gapCost_flip hf hg hk hl he) (gapCost_pos _ _) hp)
  have h₃ : (∫ p, price (heavy (heavy f)) f p) ≤ budget C a * (1+E) := by
    refine (integral_transport hj hf (heavy_int hk)).trans ?_
    apply mul_le_mul hB.2 _ (integral_nonneg (heavy_pos hf)) hp
    change massCost f ≤ 1 + E
    rw [massCost_eq hk]
    exact add_le_add le_rfl hk.energy
  apply (reading_prices hR hf hg hi hj).trans
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ (inv_nonneg.mpr hR.le)]

end FengWangKac.Boltzmann.HSU
