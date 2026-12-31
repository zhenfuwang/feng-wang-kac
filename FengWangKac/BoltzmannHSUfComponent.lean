import FengWangKac.BoltzmannHSUfDerivative

/-! # Crossing an integer differentiability threshold by uniform convergence -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade.HigherOrder
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
open Third
variable {n k j i : ℕ} {d : ℕ} {X₀ : Frame} {u₀ : Velocity}
variable {xs ys zs : List Velocity}

theorem component (hc : ContDiff ℝ 1 f) (hσ : 0 < σ)
    (hg : ∀ ⦃ξ⦄, ‖ξ‖ ≤ 1 → Gain 2 (1+σ) B (along ξ f)) (hη : ‖η‖ ≤ 1) :
    ContDiff ℝ 1 (along η f) := by
  let P (n : ℕ) := dyadic 1 n
  have hu (n : ℕ) := dyadic_mem (show (1:ℝ) ∈ Ioc 0 1 from ⟨zero_lt_one,le_rfl⟩) n
  have hl : Tendsto P atTop (𝓝[>] 0) := dyadic_limit zero_lt_one
  have hj : Summable (fun n => B*(P n)^σ) := by
    have hi := (summable_geometric_of_lt_one (by positivity) (ratio_lt hσ)).mul_left B
    refine hi.congr fun n => ?_
    rw [show P n = (1/2:ℝ)^n by simp [P,dyadic],
      ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/2),
      ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2),mul_comm σ]
  let H (n : ℕ) := fderiv ℝ (diff η (P n) f)
  have hd (n : ℕ) (v : Velocity) : ‖H (n+1) v - H n v‖ ≤ B*(P n)^σ := by
    have hh (ξ) (hξ : ‖ξ‖ = 1) :
        |diff η (P n) (along ξ f) v - diff η (P n/2) (along ξ f) v| ≤ B*(P n)^σ :=
      (hg hξ.le).halve hη (hu n) v
    have he : P (n+1) = P n/2 := dyadic_succ _ _
    have hp := (abs_nonneg _).trans (hh pole (unit_norm _))
    rw [norm_sub_rev]
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hp
    intro ξ hξ
    unfold H
    rw [he,ContinuousLinearMap.sub_apply,Real.norm_eq_abs,diff_derivative hc,diff_derivative hc]
    exact hh ξ hξ
  obtain ⟨G,hG⟩ := Third.converge hj hd
  have hh (v : Velocity) : HasFDerivAt (along η f) (G v) v :=
    hasFDerivAt_of_tendstoUniformly hG
      (fun n x => ((diff_c1 hc η (P n)).differentiable le_rfl x).hasFDerivAt)
      (fun w => (diff_limit hc η w).comp hl) v
  refine contDiff_one_iff_fderiv.mpr ⟨fun v => (hh v).differentiableAt,?_⟩
  rw [funext fun v => (hh v).fderiv]
  exact hG.continuous (Eventually.of_forall fun n =>
    (contDiff_one_iff_fderiv.mp (diff_c1 hc η (P n))).2)

theorem Holder.component (hf : Holder k α M d f) (hd : 0 < d) (hσ : 0 < σ)
    (hg : ∀ ⦃ys⦄, Fits ys 1 → ys.length = d → Gain 2 (1+σ) B (directions ys f))
    (hw : Fits xs 1) (hn : xs.length = d) : ContDiff ℝ 1 (directions xs f) := by
  induction d generalizing xs f with
  | zero => omega
  | succ d ih =>
    cases xs with
    | nil => simp at hn
    | cons ξ xs =>
      obtain ⟨hξ,hxs⟩ := fits_cons.mp hw
      rw [List.length_cons,Nat.succ.injEq] at hn
      rcases Nat.eq_zero_or_pos d with hd'|hd'
      · rw [hd'] at hn hf hg
        rw [List.length_eq_zero_iff.mp hn,directions,directions]
        exact HigherOrder.component hf.c1 hσ (fun ⦃η⦄ hη =>
          hg (fits_cons.mpr ⟨hη,fits_nil _⟩) rfl) hξ
      exact ih (f := along ξ f) (xs := xs) (hf.next hξ) hd' (fun ⦃ys⦄ hy h => hg (ys := ξ::ys) (fits_cons.mpr ⟨hξ,hy⟩)
        (by rw [List.length_cons,h])) hxs hn

end Appendix.ClassicalUpgrade.HigherOrder
end FengWangKac.Boltzmann
