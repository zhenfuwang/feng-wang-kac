import FengWangKac.BoltzmannHSEkCollision

/-! # Global L¹ Lipschitz modulus for all stopped solutions with the same initial density -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.Temporal
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.ClassicalUpgrade

variable {v w z : Velocity} {f g : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {B C D I K L M T a c A s t r γ ν₀ l Λ : ℝ}
variable {β : ℝ → ℝ} {b : Angular} {X : Spin}

theorem pointwise (hu : LogSolution b γ u T c C a A L) (hs : s ∈ Icc 0 T)
    (ht : t ∈ Icc 0 T) (v : Velocity) :
    |u s v - u t v| ≤ ∫ r in uIoc s t, |softQ b γ (freeze u T r) v| := by
  have hi := hu.integrable v
  have hs' := hi.mono_set (c := 0) (d := s)
    (by rw [uIcc_of_le hu.time]; exact uIcc_subset_Icc (left_mem_Icc.mpr hu.time) hs)
  have ht' := hi.mono_set (c := s) (d := t)
    (by rw [uIcc_of_le hu.time]; exact uIcc_subset_Icc hs ht)
  rw [abs_sub_comm,hu.equation v t ht,hu.equation v s hs,add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_add_adjacent_intervals hs' ht',add_sub_cancel_left,
    ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans_eq ?_
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  dsimp only
  rw [freeze_eq u (uIcc_subset_Icc hs ht (uIoc_subset_uIcc hr)),Real.norm_eq_abs]

theorem lipschitz (hu : LogSolution b γ u T c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    velocityL1 (u s) (u t) ≤ bound b γ (u 0) * |s-t| := by
  have hm := measurable_softQ b γ hu.curve.measurable
  have he := interval (P := fun x : ℝ × Velocity => |softQ b γ (freeze u T x.1) x.2|)
    (s := s) (t := t) (K := bound b γ (u 0)) hm.abs (fun x => abs_nonneg _)
    (fun r hr => by
      have hr' := uIcc_subset_Icc hs ht hr
      simp only [freeze_eq u hr']
      exact regular hu hb hν hγ hg hd hr')
  exact (he.mono (((hu.slice s hs).continuous.measurable.sub
    (hu.slice t ht).continuous.measurable).abs) (fun _ => abs_nonneg _)
    (pointwise hu hs ht)).le

/-- The time modulus depends on the initial Fisher information and collision
parameters alone. It is independent of the stopping time and of the Gaussian
and log-regularity bounds available on the stopped interval. -/
theorem uniform (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) (f : Velocity → ℝ) :
    ∃ K > (0:ℝ), ∀ ⦃T c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      LogSolution b γ u T c C a A L → u 0 = f →
        ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, velocityL1 (u s) (u t) ≤ K * |s-t| := by
  refine ⟨max 1 (bound b γ f), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro T c C a A L u hu he s hs t ht
  rw [← he]
  exact (lipschitz hu hb hν hγ hg hd hs ht).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))

end Fisher.Temporal
end FengWangKac.Boltzmann
