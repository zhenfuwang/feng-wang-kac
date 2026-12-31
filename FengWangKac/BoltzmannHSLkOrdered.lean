import FengWangKac.BoltzmannHSLkAbsorb

/-! # A signed Povzner bound with time-dependent damping -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Uniform
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ}


theorem mixed_drift (hγ : VerySoft γ) (hs : 0 ≤ s) (h : Relaxation.Order p X Y)
    (n : ℕ) (σ : Direction) :
    speed p ^ γ * (2 * mixed n s (cosine p σ) (X ^ 2) (Y ^ 2)) ≤
      drain n s X * (Y ^ 2 / X - 1 / 100) * width p σ := by
  have hp := Real.rpow_nonneg (speed_nonneg p) γ
  have hw := width_nonneg p σ
  have hx := h.large
  have hm := drain_pos hs hx n
  rcases le_total (2 * Y) X with hxy | hxy
  · have hc := compensation_lower hγ h hxy
    have he : shape n s (X ^ 2) * speed p ^ γ / 4 ≥ drain n s X / 100 := by
      have ht := mul_le_mul_of_nonneg_left hc hm.le
      have hh : drain n s X * (18 * X ^ 3 * speed p ^ γ) =
          18 * shape n s (X ^ 2) * speed p ^ γ := by
        unfold drain
        field_simp
      rw [hh] at ht
      linarith
    refine (mul_le_mul_of_nonneg_left (mixed_negative hs h hxy n σ) hp).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hw
    linarith only [he,mul_nonneg hm.le (div_nonneg (sq_nonneg Y) hx.le)]
  have hy : 1 / 100 ≤ Y ^ 2 / X := by
    rw [le_div_iff₀ hx]
    nlinarith [h.lower]
  exact (mul_nonpos_of_nonneg_of_nonpos hp
    (mul_nonpos_of_nonneg_of_nonpos zero_le_two (mixed_nonpos hs h n σ))).trans
    (mul_nonneg (mul_nonneg hm.le (sub_nonneg.mpr hy)) hw)

theorem recoil_charge (hs : 0 ≤ s) (h : Relaxation.Order p X Y)
    (hη : 0 < η)
    (hq : 2 * bound n * speed p ^ (γ + 2) ≤ η * speed p ^ (α + 2) + K)
    (σ : Direction) :
    speed p ^ γ * (2 * (bound n * shape n s (X ^ 2) / (X ^ 2) ^ 2) *
      (speed p ^ 2 * Y ^ 2 * width p σ)) ≤
    drain n s X * (η * (Y ^ 2 + (speed p ^ (α + 2)) ^ 2) + K * Y ^ 2 / X) *
      width p σ := by
  have hw := width_nonneg p σ
  have hx := h.large
  have hm := drain_pos hs hx n
  have hq' := radial_charge (speed_nonneg p) hη hx h.lower h.le hq
  have hp := bound_pos n
  have he : 2 * bound n * (speed p ^ γ * speed p ^ 2) * Y ^ 2 / X ≤
      2 * bound n * speed p ^ (γ + 2) * Y ^ 2 / X :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (cancel_power γ (speed_nonneg p)) (by positivity))
      (sq_nonneg Y)) hx.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (he.trans hq') hm.le) hw)
  unfold drain
  exact le_of_eq (by field_simp)

theorem ordered_estimate (hγ : VerySoft γ) (hs : 0 ≤ s) (h : Relaxation.Order p X Y)
    (hη : 0 < η) (hK : 1 ≤ K)
    (hq : 2 * bound n * speed p ^ (γ + 2) ≤ η * speed p ^ (α + 2) + K)
    (σ : Direction) :
    speed p ^ γ * mirrorSum (pairSum (test n s)) p σ ≤
      (paid n s α η (K+1) X Y (speed p) + paid n s α η (K+1) Y X (speed p)) *
        width p σ := by
  have hk : 1 ≤ K + 1 := by linarith
  have hk' := zero_lt_one.trans_le hk
  have hx := h.lower.trans h.le
  have hsmall := row_nonneg hs h.small hx (by linarith only [h.le,h.large])
    hk hη n (speed p) α
  have hp := Real.rpow_nonneg (speed_nonneg p) γ
  refine (mul_le_mul_of_nonneg_left (reflected_recoil hs h n σ) hp).trans ?_
  rw [mul_add]
  refine (add_le_add (mixed_drift hγ hs h n σ) (recoil_charge hs h hη hq σ)).trans ?_
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (width_nonneg p σ)
  refine le_trans ?_ (add_le_add (row_le hs hx hk' hη n _ _ _)
    (row_le hs h.lower hk' hη n _ _ _))
  refine le_add_of_le_of_nonneg ?_ hsmall
  unfold row
  exact le_of_eq (by ring)

end Continuation.Uniform
end FengWangKac.Boltzmann
