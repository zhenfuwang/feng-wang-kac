import FengWangKac.MomentGrowthDirected

/-!
# The uniform pair production estimate

The bound is independent of the size of the high moment. A particle
exchange cancels the part of the radial drift that cannot be estimated
uniformly in the observation variable alone.
-/

noncomputable section
open MeasureTheory

namespace FengWangKac.MomentGrowth

variable {f : Velocity → ℝ} {K : ℝ} {n : ℕ}

private theorem exchange {g : Velocity × Velocity → ℝ}
    (hi : Integrable g (volume.prod volume)) :
    (∫ p, g p + g p.swap ∂volume.prod volume) =
      2 * ∫ p, g p ∂volume.prod volume := by
  have hi' : Integrable (fun p => g p.swap) (volume.prod volume) := hi.swap
  rw [integral_add hi hi',integral_prod_swap,two_mul]

theorem Data.pair (h : Data n K f) :
    (∫ p, weighted f (directed n) p ∂volume.prod volume) ≤ bound n K := by
  have hd := h.product_directed
  have hm := h.product_major
  have hne : ∀ᵐ p : Velocity × Velocity ∂volume.prod volume, p.1 ≠ p.2 :=
    (Measure.ae_prod_iff_ae_ae (isOpen_ne_fun continuous_fst continuous_snd).measurableSet).mpr
      (ae_of_all _ ae_velocity_ne)
  have he : (∫ p, weighted f (directed n) p + weighted f (directed n) p.swap
      ∂volume.prod volume) ≤ (∫ p, weighted f (major n (radius n)) p +
      weighted f (major n (radius n)) p.swap ∂volume.prod volume) := by
    apply integral_mono_ae (hd.add hd.swap) (hm.add hm.swap)
    filter_upwards [hne] with p hp
    simp only [Pi.add_apply,Function.comp_apply,weighted,Prod.fst_swap,Prod.snd_swap]
    linarith only [mul_le_mul_of_nonneg_right (pair_bound n (radius_pos n) hp)
      (mul_nonneg (h.nonneg p.1) (h.nonneg p.2))]
  rw [exchange hd,exchange hm] at he
  refine (le_of_mul_le_mul_left he zero_lt_two).trans ?_
  rw [integral_prod _ hm]
  refine (integral_mono hm.integral_prod_left (h.integrable.mul_const (bound n K)) ?_).trans_eq ?_
  · intro v
    simp only [weighted,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (h.major_bound v).2 (h.nonneg v)
  · rw [integral_mul_const,h.mass,one_mul]

end FengWangKac.MomentGrowth
