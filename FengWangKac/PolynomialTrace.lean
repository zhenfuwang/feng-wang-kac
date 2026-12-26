import FengWangKac.PolynomialRadial

/-!
# Trace lower bound under a polynomial envelope

Summing the anisotropic lower bound in a velocity basis retains
the two tangential directions at every velocity.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace

namespace FengWangKac

theorem polynomial_relax_power {m n : ℕ} {P : ℝ} (hP : 0 < P) (hm : m ≤ n)
    (v : Velocity) : P / bracket v ^ n ≤ P / bracket v ^ m :=
  div_le_div_of_nonneg_left hP.le (pow_pos (bracket_pos v) _)
    (pow_le_pow_right₀ (bracket_ge_one v) hm)

private theorem trace_lower_from_frame {v : Velocity} {c : ℝ} {S : DiffusionFrame}
    (hc : 0 < c)
    (h : ∀ p, c * (‖p‖ ^ 2 + ‖cross v p‖ ^ 2) / bracket v ^ 3 ≤ frameQuadratic S p) :
    c / bracket v ≤ frameTrace S := by
  rw [frameTrace_eq_sum_basis]
  have he := Finset.sum_le_sum (s := univ)
    (fun i _ => h (EuclideanSpace.single i 1))
  refine le_trans ?_ he
  simp only [cross_norm_sq,EuclideanSpace.norm_single,norm_one,one_pow,mul_one,
    EuclideanSpace.inner_single_right,starRingEnd_apply,star_trivial,one_mul,
    ← sum_div, ← mul_sum, sum_add_distrib, sum_sub_distrib,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  have hv := bracket_pos v
  have hn : ∑ i, v i ^ 2 = ‖v‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]
  rw [hn,div_le_div_iff₀ hv (by positivity),pow_succ _ 2, ← mul_assoc,
    mul_le_mul_iff_of_pos_right hv,bracket_sq]
  nlinarith only [hc,mul_nonneg hc.le (sq_nonneg ‖v‖)]

theorem polynomial_trace_lower {P : ℝ} (hP : 0 < P) :
    ∃ c > (0 : ℝ), ∀ f : Velocity → ℝ, (∀ w, 0 ≤ f w) → (∫ w, f w) = 1 →
      (∀ w, f w ≤ P / bracket w ^ 7) → ∀ v,
      (∀ p, Integrable (fun w => ⟪p,coulomb (v-w) p⟫_ℝ * f w)) →
      ∀ S : DiffusionFrame, (∀ p, frameQuadratic S p = landauQuadratic f v p) →
      c / bracket v ≤ frameTrace S := by
  obtain ⟨c,hc,h⟩ := landau_anisotropic_lower (integrable_bracket_inv_four.const_mul P)
    (fun w => by have := bracket_pos w; positivity)
  refine ⟨c,hc,fun f hf hm hu v hi S hS => trace_lower_from_frame hc fun p => ?_⟩
  rw [hS]
  refine h f hf hm (ae_of_all _ fun w => ?_) v p (hi p)
  rw [← div_eq_mul_inv]
  exact (hu w).trans (polynomial_relax_power hP (by decide) w)

end FengWangKac
