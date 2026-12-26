import FengWangKac.SharpSmoothProductStep
import FengWangKac.SharpSmoothProductInsert

/-!
# An even moment bound for the normalized likelihood ratio

Each conditioning step adds at most a factor exp(C/N). We use the
same normalization throughout the induction, even for products with
strictly fewer than N coordinates.
-/

noncomputable section
open Real MeasureTheory

namespace FengWangKac.Sharp

variable {n p : ℕ} {f g : Velocity → ℝ} {b δ C t : ℝ}

def productRatio (f g : Velocity → ℝ) (V : Configuration n) :=
  tensorDensity f V / tensorDensity g V

def productWeight (p : ℕ) (f g : Velocity → ℝ) (b : ℝ) (V : Configuration n) :=
  (1 + ((productRatio f g V - 1) / b)^p) * tensorDensity g V

theorem productRatio_insert (i : Fin (n+1)) (v : Velocity) (W : Configuration n) :
    productRatio f g (insertVelocity i v W) = (f v / g v) * productRatio f g W := by
  rw [productRatio,tensorDensity_insertVelocity,tensorDensity_insertVelocity,
    mul_div_mul_comm,productRatio]

theorem RatioMoment.weight_cont (d : RatioMoment p f g δ C) :
    Continuous (productWeight (n := n) p f g b) := by
  have h₁ : Continuous (tensorDensity (N := n) f) := by
    have := d.num_cont
    unfold tensorDensity
    fun_prop
  have h₂ : Continuous (tensorDensity (N := n) g) := by
    have := d.den_cont
    unfold tensorDensity
    fun_prop
  have h₃ : Continuous (productRatio (n := n) f g) :=
    h₁.div h₂ (fun v => (tensorDensity_pos d.denominator.pos v).ne')
  exact (continuous_const.add (((h₃.sub continuous_const).div_const _).pow p)).mul h₂

theorem RatioMoment.weight_step (d : RatioMoment p f g δ C)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hb : 0 < b) (hb' : b ≤ 1) (hd : δ = t * b)
    (W : Configuration n) :
    Integrable (fun v => productWeight p f g b (insertVelocity 0 v W)) ∧
    (∫ v, productWeight p f g b (insertVelocity 0 v W)) ≤
      productWeight p f g b W * exp (productTaylorScale p * C * t^2) := by
  let q := productRatio f g W
  let z := (q - 1) / b
  have hq : |q| ≤ 1 + |z| := by
    calc
      _ = |1+b*z| := by unfold z; rw [mul_div_cancel₀ _ hb.ne']; ring_nf
      _ ≤ |(1:ℝ)| + |b*z| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_one,abs_mul,abs_of_pos hb]
        exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) hb')
  have he : (fun v => productWeight p f g b (insertVelocity 0 v W)) =
      fun v => ((1 + (z + t*q*scaledRatio f g δ v)^p) * g v) * tensorDensity g W := by
    funext v
    rw [productWeight,productRatio_insert,tensorDensity_insertVelocity,← mul_assoc]
    have hm : (f v / g v * q - 1) / b = z + t*q*scaledRatio f g δ v := by
      have hδ := d.scale
      unfold z scaledRatio
      field_simp
      rw [hd]
      ring
    rw [hm]
  obtain ⟨hi,hw⟩ := d.step ht ht' hq
  rw [he,integral_mul_const]
  refine ⟨hi.mul_const _,(mul_le_mul_of_nonneg_right hw
    (tensorDensity_pos d.denominator.pos W).le).trans_eq ?_⟩
  unfold productWeight z q
  ring

theorem RatioMoment.product_bound (d : RatioMoment p f g δ C)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hb : 0 < b) (hb' : b ≤ 1) (hd : δ = t * b)
    (n : ℕ) :
    Integrable (productWeight (n := n) p f g b) ∧
    (∫ W : Configuration n, productWeight p f g b W) ≤
      exp (productTaylorScale p * C * t^2)^n := by
  induction n with
  | zero =>
    have hz : productWeight (n := 0) p f g b = tensorDensity g := by
      funext V
      simp [productWeight,productRatio,tensorDensity,zero_pow d.order.ne']
    rw [hz,pow_zero,tensorDensity_mass_one d.denominator.mass]
    exact ⟨tensorDensity_integrable d.denominator.integrable,le_rfl⟩
  | succ n ih =>
    obtain ⟨hi,hw⟩ := insert_moment_bound d.weight_cont
      (fun V => mul_nonneg (add_nonneg zero_le_one (d.even.pow_nonneg _))
        (tensorDensity_pos d.denominator.pos V).le)
      (ih.1.mul_const _) (d.weight_step ht ht' hb hb' hd)
    rw [integral_mul_const] at hw
    rw [pow_succ]
    exact ⟨hi,hw.trans (mul_le_mul_of_nonneg_right ih.2 (exp_pos _).le)⟩

end FengWangKac.Sharp
