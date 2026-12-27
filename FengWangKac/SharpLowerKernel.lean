import FengWangKac.SharpLowerApproximation

/-! # Compact continuous truncations of weak kernels away from coincidence -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace FengWangKac.Sharp.Lower

variable {n k : ℕ} {F G X Y : Configuration n → ℝ} {a B C D M : ℝ}
open Rosenthal Ghost
variable {r : ℕ} {p l L : ℝ} {f : Velocity → ℝ}
open DualFlux
variable {A : Velocity →L[ℝ] Velocity}
variable {d c : ℝ} {P : ℝ → Configuration n → ℝ} {t T : ℝ} {u : ℝ → Velocity → ℝ}
variable {U H : ℝ}
variable {Y₂ Z₂ : Configuration 2 → ℝ} {K : Velocity × Velocity → ℝ}
  {i j : Fin n} {J : ℝ}
variable {b : InitialBounds} {σ : ℝ → Velocity → DiffusionFrame}
open First
variable {H₁ H₂ : Velocity × Velocity → ℝ}

/-- The natural test class for the symmetrized weak equation. -/
structure Kernel (C : ℝ) (K : Velocity × Velocity → ℝ) : Prop where
  test : SingularTest C K
  symm : ∀ x y, K (x,y) = K (y,x)
  cont : ∀ z : Velocity × Velocity, z.1 ≠ z.2 → ContinuousAt K z

def mask (m : ℕ) (z : Velocity × Velocity) :=
  cutoff m z.1 * cutoff m z.2 * smoothTransition ((m:ℝ) * ‖z.1-z.2‖ - 1)

def truncate (K : Velocity × Velocity → ℝ) (m : ℕ) (z : Velocity × Velocity) :=
  mask m z * K z

theorem mask_mem (m : ℕ) (z) : mask m z ∈ Icc (0:ℝ) 1 := by
  have ht (v) : cutoff m v ∈ Icc (0:ℝ) 1 := ⟨fluxCutoff_nonneg _ _,fluxCutoff_le_one _ _⟩
  exact ⟨mul_nonneg (mul_nonneg (ht _).1 (ht _).1) (smoothTransition.nonneg _),
    mul_le_one₀ (mul_le_one₀ (ht _).2 (ht _).1 (ht _).2)
      (smoothTransition.nonneg _) (smoothTransition.le_one _)⟩

theorem mask_cont (m : ℕ) : Continuous (mask m) :=
  (((cutoff_smooth m).continuous.comp continuous_fst).mul
    ((cutoff_smooth m).continuous.comp continuous_snd)).mul
      ((show ContDiff ℝ ∞ smoothTransition from smoothTransition.contDiff).continuous.comp (by fun_prop))

theorem truncate_compact (K : Velocity × Velocity → ℝ) (m : ℕ) :
    HasCompactSupport (truncate K m) := by
  have hc : IsCompact (tsupport (cutoff m)) := cutoff_compact m
  refine HasCompactSupport.of_support_subset_isCompact (hc.prod hc) ?_
  intro z hz
  refine ⟨subset_tsupport _ ?_,subset_tsupport _ ?_⟩
  · intro h
    exact hz (by simp [truncate,mask,h])
  · intro h
    exact hz (by simp [truncate,mask,h])

namespace Kernel

variable (h : Kernel C K)
include h

theorem diagonal (v : Velocity) : K (v,v) = 0 := by
  have he := h.test.2 v v
  simpa [inverse] using he

theorem truncate_cont (m : ℕ) : Continuous (truncate K m) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  by_cases hz : z.1 = z.2
  · have ht : Continuous (fun z : Velocity × Velocity => (m:ℝ) * ‖z.1-z.2‖) := by fun_prop
    have hs : ∀ᶠ w in 𝓝 z, (m:ℝ) * ‖w.1-w.2‖ < 1 :=
      (ht.tendsto z).eventually (gt_mem_nhds (by simp [hz]))
    refine (continuousAt_const (y := (0:ℝ))).congr ?_
    filter_upwards [hs] with w hw
    simp [truncate,mask,smoothTransition.zero_of_nonpos (sub_nonpos.mpr hw.le)]
  exact (mask_cont m).continuousAt.mul (h.cont z hz)

theorem truncate_test (m : ℕ) : Test (truncate K m) := by
  refine ⟨(h.truncate_cont m).measurable,?_⟩
  simpa only [Real.norm_eq_abs] using
    (truncate_compact K m).exists_bound_of_continuous (h.truncate_cont m)

theorem truncate_symm (m : ℕ) (x y : Velocity) : truncate K m (x,y) = truncate K m (y,x) := by
  simp only [truncate,mask,h.symm x y,norm_sub_rev x y,mul_comm (cutoff m x) (cutoff m y)]

theorem truncate_remainder (m : ℕ) : SingularTest C (K - truncate K m) := by
  refine ⟨h.test.1.sub (h.truncate_cont m).measurable,fun v w => ?_⟩
  obtain ⟨ha,hb⟩ := mask_mem m (v,w)
  rw [Pi.sub_apply,truncate,← one_sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hb)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ ha)).trans (h.test.2 v w)

theorem truncate_limit (z : Velocity × Velocity) :
    Tendsto (fun m => (K - truncate K m) z) atTop (𝓝 0) := by
  rcases z with ⟨v,w⟩
  by_cases hv : v = w
  · subst w
    simp [truncate,h.diagonal]
  have hn := norm_sub_pos_iff.mpr hv
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [cutoff_eventually v,cutoff_eventually w,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 / ‖v-w‖))] with m hi hj hm
  have he := smoothTransition.one_of_one_le (show 1 ≤ (m:ℝ) * ‖v-w‖ - 1 by
    linarith only [(div_le_iff₀ hn).mp hm])
  simp [truncate,mask,hi.1,hj.1,he]

end Kernel
end FengWangKac.Sharp.Lower
