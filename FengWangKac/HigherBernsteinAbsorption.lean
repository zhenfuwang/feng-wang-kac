import FengWangKac.HigherBernsteinReaction
import FengWangKac.HigherBernsteinIdentity
import FengWangKac.HigherWeights

/-!
# Absorption in the arbitrary-order Bernstein estimate

The 3^m words each contribute at most 2^m Leibniz terms. We normalize
the coefficient by nine to reuse the scalar Young inequality at order two.
-/

noncomputable section
open Real Finset
open scoped ContDiff

namespace FengWangKac
open Higher Bernstein HigherBernstein

variable {m : ℕ} {A B G P c : ℝ}

namespace HigherBernstein

def total (m : ℕ) (A B G P : ℝ) := (3 : ℝ)^m * 2^m * constant A B G P / 9

theorem total_pos (m : ℕ) (ha : 0 < A) (hb : 0 < B) (hg : 0 ≤ G) (hp : 0 < P) :
    0 < total m A B G P := by
  have hc := constant_pos ha hb hg hp
  unfold total
  positivity

namespace Bounds
variable {f : Velocity → ℝ} {σ : Velocity → DiffusionFrame}
variable (h : Bounds m A B G P c f σ)

include h

theorem collect_bound (l : List Split)
    (hl : ∀ p ∈ l, 0 < p.1.length ∧ p.1.length + p.2.length = m) (v : Velocity) :
    |collect (entries σ) f l v| ≤ l.length * (constant A B G P * scale m c (σ v) f v) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp := hl p (by simp)
    rw [collect_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact (abs_add_le _ _).trans (add_le_add (h.term_bound hp.1 hp.2 v)
      (ih fun q hq => hl q (List.mem_cons_of_mem _ hq)))

theorem commutator (I : Fin m → Fin 3) (v : Velocity) :
    |remainder (entries σ) f (List.ofFn I) v| ≤
      2^m * (constant A B G P * scale m c (σ v) f v) := by
  have he := splits_length (List.ofFn I)
  rw [List.length_ofFn] at he
  have hc := constant_pos h.a_pos h.b_pos h.g_nonneg h.p_pos
  have hs := h.scale_nonneg v
  refine (h.collect_bound _ (fun p hp => ?_) v).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  · simpa only [List.length_ofFn] using split_lengths hp
  · exact_mod_cast (show (splits (List.ofFn I)).length ≤ 2^m by omega)

theorem absorb_remainder (hm : 0 < m) (v : Velocity) :
    2 * orderedRemainder m σ f v ≤ orderedDissipation m (σ v) f v +
      cost (total m A B G P) c *
        (orderedSquare m f v / bracket v + bracket v ^ (2*m-1) * f v ^ 2) := by
  let T := √(orderedDissipation m (σ v) f v / (c / bracket v ^ 3))
  let X := √(orderedSquare m f v)
  let C := total m A B G P
  let Y := 2^m * (constant A B G P * scale m c (σ v) f v)
  let g := bracket v ^ (m-1) * f v / bracket v
  have hp := h.c_pos
  have hv := bracket_pos v
  have hc : 0 < C := total_pos m h.a_pos h.b_pos h.g_nonneg h.p_pos
  have hs := dissipation_nonneg m (σ v) f v
  have ht : c / bracket v ^ 3 * T ^ 2 = orderedDissipation m (σ v) f v := by
    unfold T
    rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ (by positivity)]
  have hx : X ^ 2 = orderedSquare m f v := Real.sq_sqrt (square_nonneg m f v)
  have hg : bracket v * g = bracket v ^ (m-1) * f v := by
    unfold g
    rw [mul_div_cancel₀ _ hv.ne']
  have hgg : bracket v ^ 3 * g ^ 2 = bracket v ^ (2*m-1) * f v ^ 2 := by
    unfold g
    rw [div_pow,← mul_div_assoc,div_eq_iff (by positivity),mul_pow,← pow_mul,
      ← mul_assoc,← pow_add,show 3 + (m-1)*2 = (2*m-1)+2 by omega,pow_add]
    ring
  calc
    _ ≤ 2 * ∑ _I : Fin m → Fin 3, X * Y := by
      unfold orderedRemainder
      apply mul_le_mul_of_nonneg_left _ zero_le_two
      refine sum_le_sum fun I _ => (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul (ordered_le I f v) (h.commutator I v) (abs_nonneg _) (Real.sqrt_nonneg _)
    _ = 9 * (2 * X * (C * (T / bracket v ^ 2 + X / bracket v + bracket v * g))) := by
      rw [hg]
      simp [Y,X,C,T,total,scale]
      ring
    _ ≤ c / bracket v ^ 3 * T ^ 2 + cost C c * (X ^ 2 / bracket v + bracket v ^ 3 * g ^ 2) :=
      Higher.absorb hv hc hp
    _ = _ := by rw [ht,hx,hgg]

end Bounds
end HigherBernstein

/-- The differential inequality in Lemma 2.8, conditional on pointwise
estimates for the lower derivatives and the diffusion coefficients. -/
theorem IsClassicalLandauSolution.ordered_inequality
    {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame} {t : ℝ}
    (h : IsClassicalLandauSolution u σ) (hm : 0 < m)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Set.Ioi 0 ×ˢ Set.univ)) (ht : 0 < t)
    (hb : Bounds m A B G P c (u t) (σ t)) (v : Velocity) :
    higherOperator (σ t v) (8 * π * u t v)
      (fun s x => orderedSquare m (u s) x / u s x) t v ≤
      -(orderedDissipation m (σ t v) (u t) v / u t v) +
      cost (total m A B G P) c *
        (orderedSquare m (u t) v / u t v / bracket v + bracket v ^ (2*m-1) * u t v) := by
  rw [h.ordered_identity hu ht hb.pos hb.regular]
  have hp := hb.pos v
  have hv := bracket_pos v
  have hr := hb.absorb_remainder hm v
  field_simp at hr ⊢
  linarith only [hr]

end FengWangKac
