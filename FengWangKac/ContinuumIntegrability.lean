import FengWangKac.ContinuumBasic

/-!
# Integrability of the pair expansion

A fourth moment suffices for the products resulting from testing the
relative score difference against an off-diagonal cross product.
-/

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace FengWangKac.Continuum

abbrev PairField := Velocity × Velocity → Velocity

def pairInner (f : Velocity → ℝ) (X Y : PairField) (z : Velocity × Velocity) :=
  ⟪X z,Y z⟫_ℝ * f z.1 * f z.2

def pairSquare (f : Velocity → ℝ) (X : PairField) (z : Velocity × Velocity) :=
  ‖X z‖ ^ 2 * f z.1 * f z.2

def diagonal (p : Velocity → Velocity) (z : Velocity × Velocity) :=
  cross z.1 (p z.1)

def offDiagonal (p : Velocity → Velocity) (z : Velocity × Velocity) :=
  cross z.1 (p z.2)

def difference (p : Velocity → Velocity) (z : Velocity × Velocity) :=
  cross (z.1 - z.2) (p z.1 - p z.2)

theorem difference_eq (p : Velocity → Velocity) (z : Velocity × Velocity) :
    difference p z = diagonal p z - offDiagonal p z.swap -
      (offDiagonal p z - diagonal p z.swap) := by
  simp only [difference,diagonal,offDiagonal,map_sub,LinearMap.sub_apply,Prod.fst_swap,
    Prod.snd_swap]

theorem continuous_cross {E : Type} [TopologicalSpace E] {g k : E → Velocity}
    (hg : Continuous g) (hk : Continuous k) : Continuous (fun x => cross (g x) (k x)) := by
  let L : Velocity →ₗ[ℝ] Velocity →L[ℝ] Velocity :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp cross
  exact (L.continuous_of_finiteDimensional.comp hg).clm_apply hk

theorem norm_cross_le (x y : Velocity) : ‖cross x y‖ ≤ ‖x‖ * ‖y‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [cross_norm_sq,mul_pow]
  exact sub_le_self _ (sq_nonneg _)

variable {f : Velocity → ℝ} {p : Velocity → Velocity} {D K L : ℝ} {X Y : PairField}

structure Growth (X : PairField) (K : ℝ) : Prop where
  continuous : Continuous X
  bound : ∀ z, ‖X z‖ ≤ K * (bracket z.1 ^ 2 * bracket z.2 ^ 2)

theorem Growth.swap (hx : Growth X K) : Growth (X ∘ Prod.swap) K := by
  refine ⟨hx.continuous.comp continuous_swap,fun z => ?_⟩
  rw [mul_comm (bracket z.1 ^ 2)]
  exact hx.bound z.swap

theorem Growth.sub (hx : Growth X K) (hy : Growth Y L) :
    Growth (fun z => X z - Y z) (K + L) := by
  refine ⟨hx.continuous.sub hy.continuous,fun z => ?_⟩
  rw [add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hx.bound z) (hy.bound z))

theorem Data.pairInner_int (h : Data f p D) (hx : Growth X K) (hy : Growth Y L) :
    Integrable (pairInner f X Y) (volume.prod volume) := by
  have hc : Continuous (pairInner f X Y) :=
    ((hx.continuous.inner hy.continuous).mul (h.density.comp continuous_fst)).mul
      (h.density.comp continuous_snd)
  refine ((h.fourth.norm.mul_prod h.fourth.norm).const_mul (K * L)).mono'
    hc.aestronglyMeasurable ?_
  filter_upwards with z
  have hb := (abs_real_inner_le_norm (X z) (Y z)).trans
    (mul_le_mul (hx.bound z) (hy.bound z) (norm_nonneg _) ((norm_nonneg _).trans (hx.bound z)))
  simp only [pairInner,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ bracket z.1 ^ 4),
    Real.norm_of_nonneg (by positivity : 0 ≤ bracket z.2 ^ 4)]
  rw [Real.norm_eq_abs (⟪_,_⟫_ℝ)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (norm_nonneg (f z.1)))
    (norm_nonneg (f z.2))).trans_eq (by ring)

theorem Data.pairSquare_int (h : Data f p D) (hx : Growth X K) :
    Integrable (pairSquare f X) (volume.prod volume) := by
  have he : pairSquare f X = pairInner f X X := by
    funext z
    rw [pairSquare,pairInner,real_inner_self_eq_norm_sq]
  rw [he]
  exact h.pairInner_int hx hx

theorem Data.diagonal_growth (h : Data f p D) : Growth (diagonal p) D := by
  refine ⟨continuous_cross continuous_fst (h.score.comp continuous_fst),fun z => ?_⟩
  have hd := h.constant
  have hv := bracket_pos z.1
  calc
    _ ≤ ‖z.1‖ * ‖p z.1‖ := norm_cross_le _ _
    _ ≤ bracket z.1 * (D * bracket z.1) :=
      mul_le_mul (norm_le_bracket _) (h.growth _) (norm_nonneg _) hv.le
    _ = D * (bracket z.1 ^ 2 * 1) := by ring
    _ ≤ _ := by gcongr; exact one_le_pow₀ (bracket_ge_one _)

theorem Data.offDiagonal_growth (h : Data f p D) : Growth (offDiagonal p) D := by
  refine ⟨continuous_cross continuous_fst (h.score.comp continuous_snd),fun z => ?_⟩
  have hd := h.constant
  have hv := bracket_pos z.1
  have hw := bracket_pos z.2
  calc
    _ ≤ ‖z.1‖ * ‖p z.2‖ := norm_cross_le _ _
    _ ≤ bracket z.1 * (D * bracket z.2) :=
      mul_le_mul (norm_le_bracket _) (h.growth _) (norm_nonneg _) hv.le
    _ = D * (bracket z.1 * bracket z.2) := by ring
    _ ≤ _ := by
      gcongr <;> exact le_self_pow₀ (bracket_ge_one _) (by decide)

theorem Data.difference_int (h : Data f p D) :
    Integrable (pairSquare f (difference p)) (volume.prod volume) := by
  have he : difference p = fun z => diagonal p z - offDiagonal p z.swap -
      (offDiagonal p z - diagonal p z.swap) := funext (difference_eq p)
  rw [he]
  exact h.pairSquare_int ((h.diagonal_growth.sub h.offDiagonal_growth.swap).sub
    (h.offDiagonal_growth.sub h.diagonal_growth.swap))

theorem Data.fixed_cross_int (h : Data f p D) (x : Velocity) :
    Integrable (fun v => ‖cross v x‖ ^ 2 * f v) := by
  refine h.integrable_mul (by decide : 2 ≤ 4)
    ((continuous_cross continuous_id (continuous_const (y := x))).norm.pow 2)
    (M := ‖x‖ ^ 2) ?_
  intro v
  rw [Real.norm_of_nonneg (sq_nonneg _),← mul_pow,mul_comm ‖x‖]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_cross_le v x).trans
    (mul_le_mul_of_nonneg_right (norm_le_bracket _) (norm_nonneg _))) _

end FengWangKac.Continuum
