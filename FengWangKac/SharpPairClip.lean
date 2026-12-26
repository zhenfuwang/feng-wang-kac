import FengWangKac.SharpPairScalar

/-!
# Pointwise estimates for the ordinary rows of a pair

The truncated square controls entropy below the threshold 16.
Above this threshold a band estimate charges entropy to mass.
-/

noncomputable section
open Real Set

namespace FengWangKac.Sharp.Pair

variable {s t a b u : ℝ}

theorem clip_range (u : ℝ) : |clip u| ≤ 1 := by
  rw [abs_le]
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem clip_square (u : ℝ) : (clip u)^2 ≤ u * clip u := by
  unfold clip
  rcases le_total u (-1) with h | h
  · rw [max_eq_left ((min_le_right _ _).trans h)]
    linarith
  rcases le_total u 1 with h' | h'
  · rw [min_eq_right h',max_eq_right h,sq]
  rw [min_eq_left h',max_eq_right (by norm_num : (-1:ℝ) ≤ 1)]
  linarith

theorem clip_upper (u : ℝ) : u * clip u ≤ u^2 := by
  nlinarith only [clip_square u,sq_nonneg (u - clip u)]

theorem clip_lower (hu : |u| ≤ 16) : u^2 ≤ 16 * (u * clip u) := by
  rw [abs_le] at hu
  unfold clip
  rcases le_total u (-1) with h | h
  · rw [max_eq_left ((min_le_right _ _).trans h)]
    nlinarith [hu.1]
  rcases le_total u 1 with h' | h'
  · rw [min_eq_right h',max_eq_right h]
    nlinarith [sq_nonneg u]
  rw [min_eq_left h',max_eq_right (by norm_num : (-1:ℝ) ≤ 1)]
  nlinarith [hu.2]

theorem ordinary_product (ha : ordinary a) (hb : ordinary b) : a*b ∈ Icc (1/4:ℝ) 4 := by
  have h := mul_le_mul ha.1 hb.1 (by norm_num : (0:ℝ) ≤ 1/2) ha.pos.le
  have h' := mul_le_mul ha.2 hb.2 hb.pos.le (by norm_num)
  exact ⟨by linarith,by linarith⟩

theorem truncated_square (hs : 0 ≤ s) (ha : ordinary a) (hb : ordinary b) :
    (s - a*b) * clip (s - a*b) ≤ 40 * (Λ s a + (b - 1)^2) := by
  have hl := lambda_pos_ref hs ha.pos
  rcases le_total s 8 with h | h
  · refine (clip_upper _).trans ?_
    have hx : (s - a)^2 ≤ 20 * Λ s a := (lambda_quadratic hs ha.pos).trans
      (mul_le_mul_of_nonneg_right (by linarith [ha.2]) hl)
    have ha' : a^2 ≤ 4 := by nlinarith [ha.2,ha.pos]
    nlinarith only [hx,mul_le_mul_of_nonneg_right ha' (sq_nonneg (b-1)),
      sq_nonneg (s-a + a*(b-1)),sq_nonneg (b-1)]
  · have ht := ordinary_product ha hb
    have hx := (abs_le.mp (clip_range (s - a*b))).2
    have he := mul_le_of_le_one_right (by linarith [ht.2] : 0 ≤ s - a*b) hx
    linarith [large_density ha h,ht.1,sq_nonneg (b - 1)]

theorem ordinary_small (hs : 0 ≤ s) (hu : s ≤ 16) (ha : ordinary a) (hb : ordinary b) :
    Λ s (a*b) ≤ 64 * ((s - a*b) * clip (s - a*b)) := by
  have ht := ordinary_product ha hb
  have ht' := mul_pos ha.pos hb.pos
  have h : |s - a*b| ≤ 16 := by rw [abs_le]; constructor <;> linarith [ht.1,ht.2]
  linarith only [lambda_upper hs ht',clip_lower h,
    mul_le_mul_of_nonneg_right ht.1 (lambda_pos_ref hs ht')]

theorem ordinary_band (j : ℕ) (hs : 16 ≤ s) (hu : s ≤ (2:ℝ)^(j+1))
    (ha : ordinary a) (hb : ordinary b) :
    Λ s (a*b) ≤ 3 * ((j:ℝ) + 1) * s := by
  have ht := ordinary_product ha hb
  have ht' := mul_pos ha.pos hb.pos
  have hs' : 0 < s := by linarith
  have h₂ : (0:ℝ) < 2 := by norm_num
  have he : s / (a*b) ≤ 2^(j+3) := by
    rw [div_le_iff₀ ht']
    refine hu.trans ?_
    rw [show j+3 = (j+1)+2 by omega,pow_add (2:ℝ) (j+1) 2,mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (by linarith [ht.1])
  have hl := log_le_log (div_pos hs' ht') he
  rw [log_pow,Nat.cast_add,Nat.cast_ofNat] at hl
  have hj : log (s / (a*b)) ≤ 3 * ((j:ℝ) + 1) := by
    nlinarith [log_le_sub_one_of_pos h₂,Nat.cast_nonneg (α := ℝ) j]
  unfold Λ
  linarith only [mul_le_mul_of_nonneg_left hj hs'.le,ht.2,hs]

end FengWangKac.Sharp.Pair
