import FengWangKac.BoltzmannPeakSeriesDetection

/-! # Canonical clipped critical height for a possibly unbounded solution -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace PeakSeries
open Appendix.Regularized LocalMass LocalMass.Interior LocalMass.Kato
open Fisher Fisher.LocalCap
open Higher (basis)
open LogPeak MassTime
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ p q G z₁ z₂ : ℝ} {X₀ : ℕ → Velocity} {V₀ : ℕ → ℝ}

/-- Essential height raised to A, with lower cutoff one and upper cutoff
2^(n A). This definition also applies at unbounded slices. -/
def clipped (A : ℝ) (u : ℝ → Velocity → ℝ) (n : ℕ) (t : ℝ) :=
  (max (reciprocal (u t)) (MassTime.radius n))^(-A)

theorem clipped_pos (A : ℝ) (u : ℝ → Velocity → ℝ) (n : ℕ) (t : ℝ) :
    0 < clipped A u n t :=
  Real.rpow_pos_of_pos ((MassTime.radius_pos n).trans_le (le_max_right _ _)) _

theorem clipped_le (ha : 0 < A) (u : ℝ → Velocity → ℝ) (n : ℕ) (t : ℝ) :
    clipped A u n t ≤ (increasing A)^n := by
  rw [← radius_inc,← Real.rpow_neg (MassTime.radius_pos n).le]
  exact Real.rpow_le_rpow_of_nonpos (MassTime.radius_pos n) (le_max_right _ _) (neg_nonpos.mpr ha.le)

theorem clipped_int (hl : S.Limit φ u) (ha : 0 < A) (n : ℕ) (s t : ℝ) :
    IntegrableOn (clipped A u n) (Ioc s t) := by
  have hm : Measurable (clipped A u n) :=
    ((reciprocal_meas hl.joint).max measurable_const).pow_const _
  refine (integrableOn_const (C := increasing A ^ n) measure_Ioc_lt_top.ne).mono'
    hm.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (clipped_pos _ _ _ _).le]
  exact clipped_le ha u n y

theorem rescale (hA : A ∈ Ioo (0:ℝ) 1) (hX : 0 < X) (hd : 0 < d)
    (hz : 0 < z) (hh : d*z^(-A) ≤ X^(1-A)) : 1 ≤ X*inverseGrowth A d z := by
  have hp := sub_pos.mpr hA.2
  rw [Real.rpow_neg hz.le,← div_eq_mul_inv] at hh
  have hi : (X⁻¹)^(1-A) ≤ z^A/d := by
    rw [Real.inv_rpow hX.le,inv_le_iff_one_le_mul₀ (by positivity),mul_comm,← mul_div_assoc,
      one_le_div hd]
    exact (div_le_iff₀ (by positivity)).mp hh
  have hr := Real.rpow_le_rpow (by positivity) hi (inv_pos.mpr hp).le
  rw [Real.rpow_rpow_inv (by positivity) hp.ne'] at hr
  rw [mul_comm]
  exact (inv_le_iff_one_le_mul₀ hX).mp hr

theorem trade (hA : A ∈ Ioo (0:ℝ) 1) (hX : 0 < X) (ht : t < T)
    (hn : X^(1-A) ≤ (T-t)*increasing A^n) (u : ℝ → Velocity → ℝ) :
    (T-t)⁻¹ ≤ clipped A u n t/X^(1-A) + X*test A T u t := by
  have hd := sub_pos.mpr ht
  have hp := clipped_pos A u n t
  by_cases he : X^(1-A) ≤ (T-t)*clipped A u n t
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg hX.le (test_nn _ _ _ _))
    rw [inv_le_iff_one_le_mul₀ hd,mul_comm,← mul_div_assoc,one_le_div (by positivity)]
    exact he
  have hz : MassTime.radius n < reciprocal (u t) := by
    by_contra! hx
    apply he
    rwa [clipped,max_eq_right hx,Real.rpow_neg (MassTime.radius_pos n).le,radius_inc]
  refine le_add_of_nonneg_of_le (by positivity) ?_
  have hi := le_of_not_ge he
  rw [clipped,max_eq_left hz.le] at hi
  rw [test,if_pos ht,← mul_div_assoc,← one_div]
  exact div_le_div_of_nonneg_right (rescale hA hX hd ((MassTime.radius_pos n).trans hz) hi) hd.le

end PeakSeries
end FengWangKac.Boltzmann.Continuation.Viscosity
