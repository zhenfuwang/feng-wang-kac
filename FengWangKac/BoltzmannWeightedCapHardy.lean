import FengWangKac.BoltzmannWeightedCapFlux

/-! # A localized Hardy inequality with a fixed annular remainder -/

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
namespace Polynomial
open PowerWeight.Retained
variable (j₀ : ℕ)

open Clipped Higher

theorem trim_int (hf : Integrable f) (x : Velocity) : Integrable (trim x f) :=
  hf.indicator measurableSet_closedBall

theorem trim_nn (hf : ∀ v, 0 ≤ f v) (x v : Velocity) : 0 ≤ trim x f v :=
  indicator_nonneg (fun _ _ => hf _) v

def unit (x : Velocity) (f : Velocity → ℝ) := (closedBall x 1).indicator f

theorem unit_int (hf : Integrable f) (x : Velocity) : Integrable (unit x f) :=
  hf.indicator measurableSet_closedBall

theorem unit_nn (hf : ∀ v, 0 ≤ f v) (x v : Velocity) : 0 ≤ unit x f v :=
  indicator_nonneg (fun _ _ => hf _) v

theorem Cutoff.estimate (hg : Cutoff g x K) (hf : LogSlice f c C a A L)
    (hp : 1 < P) (hu : 2*P < 3) (hr : 0 < r) (i : Fin 3) :
    Expected volume (localBill f g x K P r i)
      (K*(∫ v, trim x f v) + (slack P)⁻¹*(∫ v, weighted (trim x (FisherAt f)) x (P-1) r v)) := by
  obtain ⟨hj,hz⟩ := flux_identity hf (hg.field (probe_field hr hp i x))
    (ae_of_all _ fun v => (hg.regular _).mul (probe_deriv hr i P x v).differentiableAt)
    (norm_basis i).le
  have hh : Expected volume (Clipped.flux f (g*probe i P r x) (basis i)) 0 := ⟨hj,hz.le⟩
  have hm : Expected volume (trim x f) (∫ v, trim x f v) :=
    ⟨trim_int hf.density.integrable x,le_rfl⟩
  have hw : Expected volume (weighted (trim x (FisherAt f)) x (P-1) r)
      (∫ v, weighted (trim x (FisherAt f)) x (P-1) r v) :=
    ⟨weighted_int (trim_nn (fisherAt_pos hf.density) x) (trim_int (fisherAt_int hf) x)
      hr (sub_pos.mpr hp) x,le_rfl⟩
  exact ((hh.add (hm.scale hg.nonneg)).add
    (hw.scale (inv_nonneg.mpr (slack_pos hu).le))).trans (by rw [zero_add])

theorem Cutoff.lower (hg : Cutoff g x K) (hf : LogSlice f c C a A L)
    (hr : 0 < r) (hp : 1 < P) (hu : 2*P < 3) (v : Velocity) :
    3*slack P * weighted (unit x f) x P r v ≤ ∑ i : Fin 3, localBill f g x K P r i v := by
  have hz : unit x f v ≤ g v*f v := by
    unfold unit
    by_cases hv : v ∈ closedBall x 1
    · rw [indicator_of_mem hv,hg.inner v hv,one_mul]
    rw [indicator_of_notMem hv]
    exact mul_nonneg (hg.range v).1 (hf.density.pos v).le
  have hv := mul_le_mul_of_nonneg_left (lower_bills hf hr hp hu x v) (hg.range v).1
  rw [Finset.mul_sum] at hv
  refine le_trans ?_ (hv.trans (Finset.sum_le_sum fun i _ => hg.bill_le hf hp hu hr i v))
  rw [weighted,weighted,mul_left_comm (g v),← mul_assoc (g v)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hz (inverse_pos hr _ _).le)
    (mul_nonneg (by norm_num) (slack_pos hu).le)

theorem Cutoff.hardy (hg : Cutoff g x K) (hf : LogSlice f c C a A L)
    (hr : 0 < r) (hν : 0 < ν₀) (hu : ν₀ < 1) :
    total (unit x f) x (2+ν₀) r ≤ (slack ((2+ν₀)/2))⁻¹ *
      (K*(∫ v, trim x f v) + (slack ((2+ν₀)/2))⁻¹ * total (trim x (FisherAt f)) x ν₀ r) := by
  let P := (2+ν₀)/2
  have hp : 1 < P := by unfold P; linarith
  have hu' : 2*P < 3 := by unfold P; linarith
  have hs := slack_pos hu'
  have hh := Expected.sum (u := localBill f g x K P r)
    (b := fun _ => K*(∫ v, trim x f v) +
      (slack P)⁻¹ * (∫ v, weighted (trim x (FisherAt f)) x (P-1) r v))
    Finset.univ (fun i _ => hg.estimate hf hp hu' hr i)
  rw [← mul_le_mul_iff_right₀ (show 0 < 3*slack P by positivity),total,← integral_const_mul]
  have hi := weighted_int (unit_nn (fun v => (hf.density.pos v).le) x)
    (unit_int hf.density.integrable x) hr (zero_lt_one.trans hp) x
  refine (integral_mono (hi.const_mul _) hh.integrable (hg.lower hf hr hp hu')).trans
    (hh.le.trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    show P-1 = ν₀/2 by unfold P; ring]
  push_cast
  change 3 * (_ + _ * total _ _ _ _) = 3*slack P*((slack P)⁻¹*(_ + (slack P)⁻¹ * _))
  field_simp

end Polynomial
end Nested.Endpoint
end Fisher.LocalCap
end FengWangKac.Boltzmann
