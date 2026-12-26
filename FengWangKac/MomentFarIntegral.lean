import FengWangKac.MomentFar

/-!
# Integrating the complement of the diagonal cutoff

Energy and mass fix the average coefficient of the lower moment
at minus one eighth. The short-range estimate will use this term.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.MomentGrowth

variable {f : Velocity → ℝ} {K : ℝ} {n : ℕ}

theorem swap_sum_integral {g : Velocity × Velocity → ℝ}
    (hi : Integrable g (volume.prod volume)) :
    (∫ p, g p + g p.swap ∂volume.prod volume) =
      2 * ∫ p, g p ∂volume.prod volume := by
  have hi' : Integrable (fun p => g p.swap) (volume.prod volume) := hi.swap
  rw [integral_add hi hi',integral_prod_swap,two_mul]

theorem Data.far_integral (h : Data n K f) :
    Integrable (weighted f (farMajor n)) (volume.prod volume) ∧
      (∫ p, weighted f (farMajor n) p ∂volume.prod volume) =
        farCost n - (∫ v, bracket v ^ (n+1) * f v)/8 := by
  have hi := h.lower_moment (by omega : 2 ≤ n+3)
  have hj := h.lower_moment (by omega : n+1 ≤ n+3)
  have hu := (h.integrable.mul_prod h.integrable).const_mul (farCost n)
  have ht := (hi.div_const 32).sub' (h.integrable.div_const 4)
  have hv := hj.mul_prod ht
  have he (p : Velocity × Velocity) : weighted f (farMajor n) p =
      farCost n * (f p.1 * f p.2) +
      (bracket p.1 ^ (n+1) * f p.1) * (bracket p.2 ^ 2 * f p.2 / 32 - f p.2 / 4) := by
    unfold weighted farMajor
    ring
  simp_rw [show weighted f (farMajor n) = _ from funext he]
  refine ⟨hu.add'' hv,?_⟩
  rw [integral_add hu hv,integral_const_mul,integral_prod_mul f f,h.mass,
    integral_prod_mul (fun v => bracket v^(n+1) * f v)
      (fun w => bracket w ^ 2 * f w / 32 - f w / 4),
    integral_sub (hi.div_const 32) (h.integrable.div_const 4),integral_div,integral_div,
    h.second,h.mass]
  ring

theorem Data.far_bound (h : Data n K f)
    (hN : Integrable (weighted f (nearDirected n)) (volume.prod volume)) :
    (∫ p, weighted f (directed n) p ∂volume.prod volume) -
      (∫ p, weighted f (nearDirected n) p ∂volume.prod volume) ≤
        farCost n - (∫ v, bracket v ^ (n+1) * f v)/8 := by
  obtain ⟨hu,he⟩ := h.far_integral
  have hd := h.product_directed
  have hi := hd.sub' hN
  have hne : ∀ᵐ p : Velocity × Velocity ∂volume.prod volume, p.1 ≠ p.2 :=
    (Measure.ae_prod_iff_ae_ae (isOpen_ne_fun continuous_fst continuous_snd).measurableSet).mpr
      (ae_of_all _ ae_velocity_ne)
  rw [← he, ← integral_sub hd hN]
  apply le_of_mul_le_mul_left _ zero_lt_two
  rw [← swap_sum_integral hi, ← swap_sum_integral hu]
  refine integral_mono_ae (hi.add'' hi.swap) (hu.add'' hu.swap) ?_
  filter_upwards [hne] with p hp
  simp only [weighted,Prod.fst_swap,Prod.snd_swap,nearDirected,
    ← cutoff_swap p.1 p.2]
  linarith only [mul_le_mul_of_nonneg_right (far_pair n hp)
    (mul_nonneg (h.nonneg p.1) (h.nonneg p.2))]

end FengWangKac.MomentGrowth
