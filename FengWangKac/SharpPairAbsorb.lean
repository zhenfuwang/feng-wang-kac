import FengWangKac.SharpPairScalar

/-!
# Absorption for a test with small retained rows

Both the truncated test and the dyadic tail tests obey this inequality.
Keeping a fourth power of A permits a uniform elementary absorption
argument with geometric decay in the threshold.
-/

noncomputable section
open Real Set
namespace FengWangKac.Sharp.Pair

variable {u z A θ X L : ℝ}

def cutoff (A : ℝ) := 4096 * A

theorem cutoff_ge (ha : 1 ≤ A) : 1 ≤ cutoff A := by unfold cutoff; linarith

private theorem simplify_cost (hu : 0 ≤ u) (hz : 0 ≤ z) (ha : 1 ≤ A) (ht : 0 < θ)
    (hz' : cutoff A * z ≤ u) (hx : u ≤ X)
    (he : X ≤ 7*A*√u + A*√(cutoff A)*u^θ + 480*A*(2*z + z^θ)) :
    X ≤ 1000*A^2*(√u + u^θ) := by
  have hp := zero_lt_one.trans_le ha
  have hh : z ≤ u := (le_mul_of_one_le_left hz (cutoff_ge ha)).trans hz'
  have hu' := Real.rpow_nonneg hu θ
  have ht' := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hz hh ht.le) hp.le
  have hK : √(cutoff A) ≤ 64 * A := by
    apply Real.sqrt_le_iff.mpr
    unfold cutoff
    exact ⟨by positivity,by nlinarith⟩
  have hK' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK hp.le) hu'
  have hA : A ≤ A^2 := by nlinarith
  unfold cutoff at hz'
  linarith only [he,hK',ht',hz',hx,mul_le_mul_of_nonneg_right hA (sqrt_nonneg u),
    mul_le_mul_of_nonneg_right hA hu',mul_nonneg (sq_nonneg A) hu',
    mul_nonneg (sq_nonneg A) (sqrt_nonneg u)]

private theorem power_cost (hu : 0 ≤ u) (ht : θ ∈ Ioc (0:ℝ) (1/2)) (hL : 1 ≤ L)
    (hx : L*u ≤ X) :
    (√u + u^θ)*L^θ ≤ 2 * (1 + √X) := by
  have hL' := zero_le_one.trans hL
  have h₀ := (mul_nonneg hL' hu).trans hx
  have hl : L^θ ≤ √L := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hL ht.2
  have hf : √u * L^θ ≤ √X := by
    refine (mul_le_mul_of_nonneg_left hl (sqrt_nonneg u)).trans ?_
    rw [mul_comm,← Real.sqrt_mul hL']
    exact Real.sqrt_le_sqrt hx
  have hs : u^θ * L^θ ≤ X^θ := by
    rw [mul_comm,← Real.mul_rpow hL' hu]
    exact Real.rpow_le_rpow (by positivity) hx ht.1.le
  have hb : X^θ ≤ 1 + √X := by
    rcases le_total X 1 with h | h
    · exact (Real.rpow_le_one h₀ h ht.1.le).trans (le_add_of_nonneg_right (by positivity))
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le h ht.2).trans (le_add_of_nonneg_left zero_le_one)
  linarith only [hf,hs,hb]

theorem absorb (hu : 0 ≤ u) (hz : 0 ≤ z) (ha : 1 ≤ A)
    (ht : θ ∈ Ioc (0:ℝ) (1/2)) (hL : 1 ≤ L)
    (hz' : cutoff A * z ≤ u) (hx : L*u ≤ X)
    (he : X ≤ 7*A*√u + A*√(cutoff A)*u^θ + 480*A*(2*z + z^θ)) :
    X * L^θ ≤ 16000000*A^4 := by
  have hx' := (le_mul_of_one_le_left hu hL).trans hx
  have h₀ := hu.trans hx'
  have hl := Real.one_le_rpow hL ht.1.le
  have hm : X * L^θ ≤ 2000*A^2 * (1 + √X) := by
    have hs := simplify_cost hu hz ha ht.1 hz' hx' he
    linarith only [mul_le_mul_of_nonneg_right hs (zero_le_one.trans hl),
      mul_le_mul_of_nonneg_left (power_cost hu ht hL hx) (sq_nonneg A)]
  have h := sq_nonneg (√X - 2000*A^2)
  rw [sub_sq,Real.sq_sqrt h₀] at h
  have ha' : A^2 ≤ A^4 := pow_le_pow_right₀ ha (by norm_num)
  linarith only [h,hm,ha',le_mul_of_one_le_right h₀ hl,show 0 ≤ A^4 by positivity]

end FengWangKac.Sharp.Pair
