import FengWangKac.SharpDualTwistExpense

/-! # Uniform compensation on the third group for a skew test -/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace
namespace FengWangKac.Sharp.DualFlux
open Rosenthal Ghost Split

variable {N n m r : ℕ} {l L G H p M B D : ℝ} {f g : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A C F : Configuration N → Configuration N}
  {φ : Velocity → Velocity} {k : ℕ} {μ : Measure Velocity} {d : Layout N n k}


def chargeCost (l L G H : ℝ) (r : ℕ) :=
  2 * skewCost l L G H r * (64 * eigenCost l L 5 r + divCost l L G r)

private theorem charge_arithmetic {s u v : ℝ} (hn : n ≤ k) (hk : 0 < k)
    (hs : 0 ≤ s) (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : 0 ≤ D) :
    64 / k * (n * (2*s*u*D)) ≤ 2*s*(64*u+v)*D ∧
    n * (2*s*(v/k)*D) ≤ 2*s*(64*u+v)*D := by
  have ha : (n:ℝ)/k ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hn)
  constructor
  · rw [show 64 / (k:ℝ) * (n * (2*s*u*D)) = ((n:ℝ)/k) * (2*s*(64*u)*D) by ring]
    exact (mul_le_of_le_one_left (by positivity) ha).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hv) (by positivity)) hd)
  · rw [show (n:ℝ) * (2*s*(v/k)*D) = ((n:ℝ)/k) * (2*s*v*D) by ring]
    exact (mul_le_of_le_one_left (by positivity) ha).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)) hd)

theorem Frame.charge_group (h : Frame l L G H p M r f P R A)
    (t : Observable P f g φ D) (d : Layout N n k) (hn : 0 < n)
    (hk : N/3 ≤ k) (hs : N ≤ 4*k) (hnk : n ≤ k) :
    let μ := (h.profile.toPositiveDensity.law : Measure Velocity)
    GroupBound (trailing d) μ R (2-p) f (twistCharge μ φ) (chargeCost l L G H r * D) := by
  intro μ
  haveI : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (h.profile.toPositiveDensity.law : Measure Velocity))
  have hr : (1:ℝ) ≤ r := by exact_mod_cast h.order
  have hkn := h.size.trans (Nat.cast_le.mpr hk)
  have he := trailing_positive h.lower h.upper h.profile (by linarith) d
  obtain ⟨ia,ba⟩ := h.charge_cost t d hn fifth_measurable
    (fifth_moment h.lower h.upper h.order (by linarith) h.profile)
  obtain ⟨ib,bb⟩ := h.charge_cost t d hn (divWeight_measurable h.flux)
    (divWeight_moment h.lower h.upper h.order (by linarith) h.profile h.flux h.diff)
  have hq := twistCharge_meas (μ := μ) (n := n) t.cont
  have ht := compensator_expense (trailing d) h.positive hs h.ratio.meas h.ratio.pos hq he ia ba
  have hx := charge_arithmetic hnk (hn.trans_le hnk)
    (skewCost_nonneg h.lower h.upper G H h.order)
    (eigenCost_pos l L 5 r).le (divCost_pos l L G r).le (t.nonneg h.profile.toPositiveDensity)
  exact ⟨he,hq,⟨ht.meas,ht.int,ht.bound.trans hx.1⟩,ib,bb.trans hx.2⟩

end FengWangKac.Sharp.DualFlux
