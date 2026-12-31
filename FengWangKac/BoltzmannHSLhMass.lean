import FengWangKac.BoltzmannHSLhHardy

/-! # A power bound for the mass of any ball from clipped Hessian moments -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.Clipped
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

open Appendix.ClassicalUpgrade Higher
variable {i j : Fin 3} {ξ η₀ : Velocity} {Λ α η₁ κ n₀ : ℝ}
variable {u : ℝ → Velocity → ℝ}
variable {v₀ v w x y z X Y Z U D' : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : ℝ} {b : Angular} {W : Pair → ℝ} {S : Shell}


open Continuation.Morrey

def factor (p : ℝ) := 2^p/(3*slack p) * (3*(slack p)^(1-2*p)*16)

theorem factor_pos (hu : 2*p < 3) : 0 < factor p := by
  have hh := slack_pos hu
  unfold factor
  positivity

theorem expense_expected (hf : LogSlice f c C a A L) (hp : 1 < p)
    (hu : 2*p < 3) (hi : Expected volume (price f p i) K) (hr : 0 < r) (x : Velocity) :
    Expected volume (expense f p r x i) ((slack p)^(1-2*p) * (16*K)) := by
  obtain ⟨hj,hz⟩ := flux_identity hf (probe_field hr hp i x)
    (ae_of_all _ fun v => (probe_deriv hr i p x v).differentiableAt) (norm_basis i).le
  have hh : Expected volume (flux f (probe i p r x) (basis i)) 0 := ⟨hj,hz.le⟩
  have hs := slack_pos hu
  exact (hh.add ((score_estimate hf hp hu hi).scale
    (by positivity : 0 ≤ (slack p)^(1-2*p)))).trans (by simp)

theorem mass_bound (hf : LogSlice f c C a A L) (hp : 1 < p)
    (hu : 2*p < 3) (hi : ∀ i, Expected volume (price f p i) K) (hr : 0 < r) (x : Velocity) :
    mass x r f ≤ factor p * K * r^(2*p) := by
  have hs := slack_pos hu
  have hh := Expected.sum (u := expense f p r x)
    (b := fun _ => (slack p)^(1-2*p) * (16*K)) Finset.univ
      (fun i _ => expense_expected hf hp hu (hi i) hr x)
  have he := (hh.scale (by positivity : 0 ≤ 2^p/(3*slack p) * r^(2*p))).mono
    (local_measurable hf.continuous _ _) (local_nonneg hf.density _ _)
      (hardy_local hf hr hp hu x)
  refine he.le.trans (le_of_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,factor]
  norm_num
  ring

theorem mass_tail (hf : LogSlice f c C a A L) (hr : r ≤ 1) {n : ℕ} (hn : 0 < n)
    (x : Velocity) :
    bracket x ^ n * mass x r f ≤ 2^n * Relaxation.moment n f := by
  have hm := local_expected hf.density x r
  have hj := Relaxation.weight_int hf hn
  have hw := bracket_pos x
  rw [Continuation.Morrey.mass,Relaxation.moment,← integral_const_mul,← integral_const_mul]
  refine integral_mono (hm.integrable.const_mul _) (hj.const_mul _) fun v => ?_
  have hp := hf.density.pos v
  have hv := bracket_pos v
  rw [localPart,Relaxation.weight]
  by_cases he : v ∈ closedBall x r
  · rw [indicator_of_mem he,← mul_assoc,← mul_pow]
    have hh : ‖x-v‖ ≤ 1 := by
      rw [norm_sub_rev,← dist_eq_norm]
      exact (mem_closedBall.mp he).trans hr
    have ht := local_bracket hh v
    rw [add_sub_cancel] at ht
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw.le ht _) hp.le
  rw [indicator_of_notMem he,mul_zero]
  positivity

end Fisher.Clipped
end FengWangKac.Boltzmann
