import FengWangKac.SharpRosenthalSplit

/-!
# Estimating the two higher moments of a centered kernel

A bound B/m on each row absorbs the intermediate moment after
the two applications of the moment recursion. The same B can
also cover the square of the uniform bound on the kernel.
-/

noncomputable section
open MeasureTheory Real Finset

namespace FengWangKac.Sharp.Rosenthal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {H : α × α → ℝ} {m r : ℕ} {B : ℝ}

private theorem powerBound {z b : ℝ} (hr : 0 < r) (hz : 0 ≤ z) (hb : z ≤ b) :
    z^r ≤ b^(r-1)*z := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz hb (r-1)) hz)
  rw [← pow_succ,Nat.sub_add_cancel hr]

theorem moment_row (hr : 0 < r) (h : Test H)
    (hb : ∀ᵐ x ∂μ, rowVariance μ H x ≤ B) :
    (∫ x, rowVariance μ H x ^ r ∂μ) ≤ B^(r-1)*variance μ H := by
  have hv := rowVariance_test h μ
  unfold variance
  rw [← integral_const_mul]
  exact integral_mono_ae ((hv.pow _).integ _) ((hv.integ _).const_mul _)
    (hb.mono fun _ hx => powerBound hr (rowVariance_nonneg _ _ _) hx)

theorem moment_joint (hr : 0 < r) (h : Test H) (hb : ∀ z, H z ^ 2 ≤ B) :
    (∫ x, ∫ y, (H (x,y)^2)^r ∂μ ∂μ) ≤ B^(r-1)*variance μ H := by
  have hv := rowVariance_test h μ
  unfold variance
  rw [← integral_const_mul]
  refine integral_mono ((((h.pow 2).pow _).int μ).integ μ) ((hv.integ μ).const_mul _) ?_
  intro x
  have hi := (row h x).pow 2
  dsimp only [rowVariance]
  rw [← integral_const_mul]
  exact integral_mono ((hi.pow r).integ μ) ((hi.integ μ).const_mul _)
    (fun y => powerBound hr (sq_nonneg _) (hb _))

private theorem moment_algebra {v n I J A : ℝ} (hr : 0 < r) (hn : 0 < n)
    (hv : 0 ≤ v) (hB : 1 ≤ B)
    (hi : I ≤ (B/n)^(r-1)*v) (hj : J ≤ B^(r-1)*v) :
    A * (n^r * (A * ((n*v)^r + n*I)) + n * (A * (n^r * I + n * J))) ≤
      3 * A^2 * ((n^2*v)^r + B^r * (n^2*v)) := by
  have hb := zero_lt_one.trans_le hB
  have he : n^r * (B/n)^(r-1) = n * B^(r-1) := by
    rw [div_pow,← mul_div_assoc,div_eq_iff (by positivity),mul_right_comm n,
      ← pow_succ',Nat.sub_add_cancel hr]
  have h₁ : n^r * (n * I) ≤ B^r * (n^2*v) := by
    have ht : B^(r-1) ≤ B^r := pow_le_pow_right₀ hB (by omega)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi hn.le)
      (pow_nonneg hn.le _)).trans ?_
    rw [mul_left_comm,← mul_assoc (n^r),he]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ n^2*v))
  have h₂ : n * (n * J) ≤ B^r * (n^2*v) := by
    have ht : B^(r-1) ≤ B^r := pow_le_pow_right₀ hB (by omega)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj hn.le) hn.le).trans ?_
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ n^2*v))
  have e : n^r * (n*v)^r = (n^2*v)^r := by rw [← mul_pow,← mul_assoc,sq]
  have h₃ : 0 ≤ (n^2*v)^r := by positivity
  linarith only [congrArg (fun z => A^2 * z) e,mul_le_mul_of_nonneg_left h₁ (sq_nonneg A),
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg A),mul_nonneg (sq_nonneg A) h₃]

theorem split_moment (hm : 0 < m) (hr : 0 < r) (h : Test H)
    (hs : ∀ x y, H (x,y) = H (y,x)) (h₀ : ∀ x, (∫ y, H (x,y) ∂μ) = 0)
    (hB : 1 ≤ B) (hb : ∀ z, H z ^ 2 ≤ B)
    (hv : ∀ᵐ x ∂μ, rowVariance μ H x ≤ B/m) (s : Finset (Fin m)) :
    (∫ X, (splitSum H s X ^ 2)^r ∂law μ m) ≤
      3 * momentScale r ^ 2 * (((m:ℝ)^2*variance μ H)^r + B^r * ((m:ℝ)^2*variance μ H)) := by
  have ha := (momentScale_pos r).le
  refine (split_bound hm hr h hs h₀ s).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (hilbert hm hr h hs h₀ sᶜ) (by positivity))
    (mul_le_mul_of_nonneg_left (scalar_sections hm hr h h₀ sᶜ) (by positivity))) ha).trans ?_
  exact moment_algebra hr (by positivity) (variance_nonneg μ H) hB
    (moment_row hr h hv) (moment_joint hr h hb)

end FengWangKac.Sharp.Rosenthal
