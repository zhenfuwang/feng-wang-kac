import FengWangKac.SharpSmoothProduct

/-!
# Real moment bounds at the square-root scale

At t = N^(-1/2) the conditioning factors multiply to a constant.
All positive real orders below the chosen even order are covered by
the same integrable majorant.
-/

noncomputable section
open Real MeasureTheory

namespace FengWangKac.Sharp

variable {N p : ℕ} {f g : Velocity → ℝ} {b δ C r : ℝ}

theorem RatioMoment.tensor_bound (d : RatioMoment p f g δ C)
    (hN : 0 < N) (hs : √(N:ℝ) * δ ≤ 1) :
    Integrable (productWeight (n := N) p f g (√(N:ℝ)*δ)) ∧
    (∫ V : Configuration N, productWeight p f g (√(N:ℝ)*δ) V) ≤
      exp (productTaylorScale p * C) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have ht : 1 ≤ √(N:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hN)
  have ht' : 0 < √(N:ℝ) := zero_lt_one.trans_le ht
  have hd := d.scale
  obtain ⟨hi,hw⟩ := d.product_bound (inv_nonneg.mpr ht'.le)
    (inv_le_one_of_one_le₀ ht) (mul_pos ht' hd) hs (by rw [inv_mul_cancel_left₀ ht'.ne']) N
  refine ⟨hi,hw.trans_eq ?_⟩
  rw [← Real.exp_nat_mul,inv_pow,sq_sqrt hn.le,mul_left_comm,mul_inv_cancel₀ hn.ne',mul_one]

theorem abs_rpow_even_bound (he : Even p) (hr : 0 < r) (hr' : r ≤ p) (x : ℝ) :
    |x| ^ r ≤ 1 + x^p := by
  rcases le_total |x| 1 with h | h
  · exact (rpow_le_one (abs_nonneg _) h hr.le).trans (le_add_of_nonneg_right (he.pow_nonneg _))
  refine (rpow_le_rpow_of_exponent_le h hr').trans ?_
  rw [Real.rpow_natCast,he.pow_abs]
  exact le_add_of_nonneg_left zero_le_one

theorem RatioMoment.real_moment (d : RatioMoment p f g δ C)
    (hN : 0 < N) (hs : √(N:ℝ) * δ ≤ 1) (hr : 0 < r) (hr' : r ≤ p) :
    Integrable (fun V : Configuration N =>
      |productRatio f g V - 1| ^ r * tensorDensity g V) ∧
    (∫ V : Configuration N, |productRatio f g V - 1| ^ r * tensorDensity g V) ≤
      (exp (productTaylorScale p * C / r) * (√(N:ℝ) * δ)) ^ r := by
  let b := √(N:ℝ) * δ
  have hb : 0 < b := mul_pos (sqrt_pos.mpr (by exact_mod_cast hN)) d.scale
  obtain ⟨hi,hw⟩ := d.tensor_bound hN hs
  let M := fun V : Configuration N => productWeight p f g b V * b^r
  have hM : Integrable M := hi.mul_const _
  have h₁ : Continuous (tensorDensity (N := N) f) := by
    have := d.num_cont
    unfold tensorDensity
    fun_prop
  have h₂ : Continuous (tensorDensity (N := N) g) := by
    have := d.den_cont
    unfold tensorDensity
    fun_prop
  have h₃ : Continuous (productRatio (n := N) f g) :=
    h₁.div h₂ (fun v => (tensorDensity_pos d.denominator.pos v).ne')
  have ha (V : Configuration N) :
      |productRatio f g V - 1| ^ r * tensorDensity g V ≤ M V := by
    have hd := mul_le_mul_of_nonneg_right (abs_rpow_even_bound d.even hr hr'
      ((productRatio f g V - 1) / b)) (tensorDensity_pos d.denominator.pos V).le
    rw [abs_div,abs_of_pos hb,Real.div_rpow (abs_nonneg _) hb.le,div_mul_eq_mul_div] at hd
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hb r)).mp hd
  have hm : Continuous (fun V : Configuration N =>
      |productRatio f g V - 1| ^ r * tensorDensity g V) :=
    (((h₃.sub continuous_const).abs.rpow_const (fun _ => Or.inr hr.le))).mul h₂
  have hX : Integrable (fun V : Configuration N =>
      |productRatio f g V - 1| ^ r * tensorDensity g V) := by
    refine hM.mono' hm.aestronglyMeasurable (ae_of_all _ fun V => ?_)
    dsimp only
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (tensorDensity_pos d.denominator.pos V).le)]
    exact ha V
  refine ⟨hX,(integral_mono hX hM ha).trans ?_⟩
  unfold M
  rw [integral_mul_const,Real.mul_rpow (exp_pos _).le hb.le,
    ← Real.exp_mul,div_mul_cancel₀ _ hr.ne']
  exact mul_le_mul_of_nonneg_right hw (Real.rpow_nonneg hb.le r)

end FengWangKac.Sharp
