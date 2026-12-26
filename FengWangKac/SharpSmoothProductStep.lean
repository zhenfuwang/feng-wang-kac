import FengWangKac.SharpSmoothProductTaylor
import FengWangKac.SharpSmoothRatios

/-!
# Conditional even moments for the centered product

The centered single-label deviation is normalized by δ. Its even moment
is uniformly bounded by the ratio estimate. Averaging the Taylor bound
in this one variable incurs a factor at most exp(C t²).
-/

noncomputable section
open Real MeasureTheory

namespace FengWangKac.Sharp

variable {p : ℕ} {f g : Velocity → ℝ} {δ C t z q : ℝ}

def scaledRatio (f g : Velocity → ℝ) (δ : ℝ) (v : Velocity) :=
  (f v / g v - 1) / δ

structure RatioMoment (p : ℕ) (f g : Velocity → ℝ) (δ C : ℝ) : Prop where
  numerator : PositiveDensity f
  denominator : PositiveDensity g
  num_cont : Continuous f
  den_cont : Continuous g
  order : 0 < p
  even : Even p
  scale : 0 < δ
  integrable : Integrable (fun v => (1 + scaledRatio f g δ v ^ p) * g v)
  bound : (∫ v, (1 + scaledRatio f g δ v ^ p) * g v) ≤ C

theorem RatioMoment.centered (d : RatioMoment p f g δ C) :
    Integrable (fun v => scaledRatio f g δ v * g v) ∧
    (∫ v, scaledRatio f g δ v * g v) = 0 := by
  have he : (fun v => scaledRatio f g δ v * g v) = fun v => (f v - g v) / δ := by
    funext v
    rw [scaledRatio,div_mul_eq_mul_div,sub_mul,div_mul_cancel₀ _ (d.denominator.pos v).ne',one_mul]
  rw [he,integral_div,integral_sub d.numerator.integrable d.denominator.integrable,
    d.numerator.mass,d.denominator.mass,sub_self,zero_div]
  exact ⟨(d.numerator.integrable.sub d.denominator.integrable).div_const _,rfl⟩

theorem RatioMoment.continuous (d : RatioMoment p f g δ C) : Continuous (scaledRatio f g δ) :=
  ((d.num_cont.div d.den_cont (fun v => (d.denominator.pos v).ne')).sub
    continuous_const).div_const _

theorem RatioMoment.step (d : RatioMoment p f g δ C)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hq : |q| ≤ 1 + |z|) :
    Integrable (fun v => (1 + (z + t*q*scaledRatio f g δ v)^p) * g v) ∧
    (∫ v, (1 + (z + t*q*scaledRatio f g δ v)^p) * g v) ≤
      (1 + z^p) * exp (productTaylorScale p * C * t^2) := by
  obtain ⟨a,ha⟩ := product_taylor d.order d.even ht ht' hq
  let x := scaledRatio f g δ
  let b := (1+z^p) * productTaylorScale p * t^2
  let M (v) := (1+z^p)*g v + a * (x v * g v) + b * ((1+x v ^ p)*g v)
  have hz := d.even.pow_nonneg z
  have hb := mul_nonneg (mul_nonneg (add_nonneg zero_le_one hz) (productTaylorScale_nonneg p))
    (sq_nonneg t)
  obtain ⟨hi,hc⟩ := d.centered
  have h₁ := (d.denominator.integrable.const_mul (1+z^p)).add'' (hi.const_mul a)
  have hM : Integrable M := h₁.add'' (d.integrable.const_mul b)
  have hw (v) : (1 + (z + t*q*x v)^p) * g v ≤ M v := by
    refine (mul_le_mul_of_nonneg_right (ha (x v)) (d.denominator.pos v).le).trans_eq ?_
    unfold M b
    ring
  have hX : Continuous (fun v => (1 + (z + t*q*x v)^p) * g v) :=
    (continuous_const.add ((continuous_const.add
      (continuous_const.mul d.continuous)).pow p)).mul d.den_cont
  have hY : Integrable (fun v => (1 + (z + t*q*x v)^p) * g v) := by
    refine hM.mono' hX.aestronglyMeasurable (ae_of_all _ fun v => ?_)
    dsimp only
    rw [Real.norm_of_nonneg (mul_nonneg (add_nonneg zero_le_one
      (d.even.pow_nonneg _)) (d.denominator.pos v).le)]
    exact hw v
  refine ⟨hY,(integral_mono hY hM hw).trans ?_⟩
  unfold M x
  rw [integral_add h₁ (d.integrable.const_mul b),integral_add
    (d.denominator.integrable.const_mul _) (hi.const_mul a),integral_const_mul,
    integral_const_mul,integral_const_mul,d.denominator.mass,hc,mul_one,mul_zero,add_zero]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left d.bound hb)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _)
    (add_nonneg zero_le_one hz))
  exact le_of_eq (by ring)

end FengWangKac.Sharp
