import FengWangKac.BoltzmannHSEaaProfile

/-! # Hardy estimate for the entire stack of ball masses -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.LocalCap
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {v₀ v w x y z X Y Z U D' : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : Pair} {b : Angular} {W : Pair → ℝ} {S : Shell}


namespace Nested.Endpoint
variable {H J G P Q V W' I k ι : ℝ}

variable {n i j : ℕ} {θ α : ℝ}

open Clipped Higher

def total (f : Velocity → ℝ) (x : Velocity) (P r : ℝ) :=
  ∫ v, weighted f x (P/2) r v

theorem total_nonneg (hf : ∀ v, 0 ≤ f v) (x : Velocity) (P : ℝ) (hr : 0 < r) :
    0 ≤ total f x P r :=
  integral_nonneg fun _ => mul_nonneg (hf _) (inverse_pos hr _ _).le

theorem total_anti (hf : ∀ v, 0 ≤ f v) (hi : Integrable f)
    (x : Velocity) (hp : 0 < P) (hr : 0 < r) (hs : r ≤ s) :
    total f x P s ≤ total f x P r := by
  refine integral_mono (weighted_int hf hi (hr.trans_le hs) (half_pos hp) x)
    (weighted_int hf hi hr (half_pos hp) x) fun v =>
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
        (radius_pos hr (v-x)) ?_ (by linarith : -(P/2) ≤ 0)) (hf _)
  unfold Clipped.radius
  linarith only [pow_le_pow_left₀ hr.le hs 2]

theorem lower_bills (hf : LogSlice f c C a A L) (hr : 0 < r) (hp : 1 < P)
    (hu : 2*P < 3) (x v : Velocity) :
    3*slack P * weighted f x P r v ≤ ∑ i : Fin 3, bill f P r x i v := by
  refine le_trans ?_ (Finset.sum_le_sum fun i _ => bill_bound hf hr hu x i v)
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  norm_num
  unfold weighted slack
  linarith only [mul_le_mul_of_nonneg_left (divergence_bound hr hp x v) (hf.density.pos v).le]

theorem hardy (hf : LogSlice f c C a A L) (hr : 0 < r) (hν : 0 < ν₀) (hu : ν₀ < 1)
    (x : Velocity) :
    total f x (2+ν₀) r ≤ ((slack ((2+ν₀)/2))⁻¹)^2 * total (FisherAt f) x ν₀ r := by
  let P := (2+ν₀)/2
  have hp : 1 < P := by unfold P; linarith
  have hp' : 0 < P := zero_lt_one.trans hp
  have hu' : 2*P < 3 := by unfold P; linarith
  have hs := slack_pos hu'
  have ht : (∫ v, weighted (FisherAt f) x (P-1) r v) ≤ total (FisherAt f) x ν₀ r := by
    rw [show P-1 = ν₀/2 by unfold P; ring]
    exact le_rfl
  have hh := Expected.sum (u := bill f P r x)
    (b := fun _ => (slack P)⁻¹ * total (FisherAt f) x ν₀ r) Finset.univ
    (fun i _ => bill_expected hf hp hu' hr x i ht)
  rw [← mul_le_mul_iff_right₀ (show 0 < 3*slack P by positivity),total,← integral_const_mul]
  refine (integral_mono ((weighted_int (fun v => (hf.density.pos v).le)
    hf.density.integrable hr hp' x).const_mul _) hh.integrable (lower_bills hf hr hp hu' x)).trans
      (hh.le.trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  change _ = 3*slack P*((slack P)⁻¹^2*_)
  field_simp

theorem stack (hν : 0 < ν₀) (hu : ν₀ < 1) :
    ∃ N > (0:ℝ), ∀ ⦃c C a A L : ℝ⦄ ⦃f : Velocity → ℝ⦄, LogSlice f c C a A L →
      ∀ x, ∀ ⦃r s : ℝ⦄, 0 < r → r ≤ s → ∀ n,
        powerSum f x (2+ν₀) s n ≤ N*total (FisherAt f) x ν₀ (scale r n) := by
  have hp : 0 < 2+ν₀ := by linarith
  have ht := slack_pos (show 2*((2+ν₀)/2)<3 by linarith)
  have hs : 0 < 1-(2:ℝ)^(-(2+ν₀)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  refine ⟨(2:ℝ)^((2+ν₀)/2)*(slack ((2+ν₀)/2))⁻¹^2/(1-(2:ℝ)^(-(2+ν₀))),by positivity,?_⟩
  intro c C a A L f hf x r s hr h n
  have hm (v : Velocity) := (hf.density.pos v).le
  have h₁ := (profiles hm hf.density.integrable hp (hr.trans_le h) x n).1
  have h₂ := total_anti hm hf.density.integrable x hp (scale_pos hr n)
    (show scale r n ≤ scale s n by unfold scale; gcongr)
  rw [← mul_le_mul_iff_right₀ hs]
  refine h₁.trans ((mul_le_mul_of_nonneg_left
    (h₂.trans (hardy hf (scale_pos hr n) hν hu x)) (by positivity)).trans_eq ?_)
  field_simp

end Nested.Endpoint
end Fisher.LocalCap
end FengWangKac.Boltzmann
