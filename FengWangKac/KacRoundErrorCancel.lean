import FengWangKac.KacRoundErrorKernel

/-!
# Cancellation of the angular commutator kernel

The shifted kernel times the difference of collision weights is a
smooth compact test, since its support avoids coincidences. Angular
invariance of the collision weight makes the commutator kernel exactly
the negative angular derivative of this test, so its integral vanishes.
-/

noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace FengWangKac.KacRoundError

variable {N : ℕ} {V W : Configuration N} {n : ℕ} {i j : Fin N}
  {L : Set (Configuration N)} {F : Configuration N → ℝ}

private def test (i j : Fin N) (n : ℕ) (V : Configuration N) :=
  shifted n V * (fun W => coeff i j W - coeff i j V)

private theorem test_smooth (hd : ∀ W ∈ tsupport (shifted n V), W i ≠ W j) :
    ContDiff ℝ ∞ (test i j n V) := by
  rw [contDiff_iff_contDiffAt]
  intro W
  by_cases hw : W ∈ tsupport (shifted n V)
  · exact (shift_smooth n V).contDiffAt.mul ((smooth (hd W hw)).sub contDiffAt_const)
  · have hz : W ∉ tsupport (test i j n V) := fun h => hw (tsupport_mul_subset_left h)
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hz)

private theorem test_angular (hd : ∀ W ∈ tsupport (shifted n V), W i ≠ W j)
    (k : Fin 3) (W : Configuration N) :
    errorKernel i j k n V W = -angular (test i j n V) i j k W := by
  by_cases hw : W ∈ tsupport (shifted n V)
  · have hg := (smooth (hd W hw)).differentiableAt (by simp)
    have he : angular (fun Y => coeff i j Y - coeff i j V) i j k W = 0 := by
      rw [angular_eq_fderiv (hg.sub_const _),fderiv_sub_const,← angular_eq_fderiv hg]
      exact invariant (hd W hw) k
    rw [errorKernel,dKernel_eq,test,angular_mul ((shift_smooth n V).differentiable (by simp) W)
      (hg.sub_const _),he]
    ring
  · have hz : W ∉ tsupport (test i j n V) := fun h => hw (tsupport_mul_subset_left h)
    rw [errorKernel,dKernel_zero hw,zero_mul,angular_eq_inner,particleGradient_zero_outside hz,
      particleGradient_zero_outside hz,sub_zero,inner_zero_left,neg_zero]

theorem cancellation (hd : ∀ W ∈ tsupport (shifted n V), W i ≠ W j) (k : Fin 3) :
    Continuous (errorKernel i j k n V) ∧ HasCompactSupport (errorKernel i j k n V) ∧
    (∫ W, errorKernel i j k n V W) = 0 := by
  have hc := test_smooth hd
  have hk : HasCompactSupport (test i j n V) := (shift_compact n V).mul_right
  rw [show errorKernel i j k n V = - angular (test i j n V) i j k from
    funext (test_angular hd k)]
  refine ⟨(contDiff_angular hc i j k).continuous.neg,
    (compact_angular (hc.differentiable (by simp)) hk i j k).neg,?_⟩
  simp only [Pi.neg_apply,integral_neg,integral_angular hc hk i j k,neg_zero]

theorem error_centered (hL : IsCompact L) (hs : ∀ W ∈ L, Function.Injective W)
    (hij : i ≠ j) (hi : Integrable F) (k : Fin 3)
    (hb : ∀ W, ‖V-W‖ ≤ 1 / ((n : ℝ) + 1) → W ∈ L) :
    angularError L F i j k n V = ∫ W, errorKernel i j k n V W * (F W - F V) := by
  obtain ⟨hc,hk,he⟩ := cancellation (n := n) (V := V)
    (fun W hw => (hs W (hb W (shift_support hw))).ne hij) k
  have hi' : Integrable (fun W => errorKernel i j k n V W * F W) :=
    hi.bdd_mul hc.aestronglyMeasurable (hk.exists_bound_of_continuous hc)
  have hj := (hc.integrable_of_hasCompactSupport hk (μ := volume)).mul_const (F V)
  simp only [mul_sub]
  rw [integral_sub hi' hj,integral_mul_const,he,zero_mul,sub_zero]
  exact error_integral hL hs hij hi k hb

end FengWangKac.KacRoundError
