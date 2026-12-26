import FengWangKac.KacRoundErrorWeight
import FengWangKac.KacAngularFluxBasic

/-!
# The kernel of the angular commutator

An angular derivative of the mollification is integration against the
derivative of the kernel. Multiplying by the increment of the inverse
cube weight gives the commutator kernel.
-/

noncomputable section
open MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace

namespace FengWangKac.KacRoundError

open KacAngular

variable {N : ℕ} {V W : Configuration N} {n : ℕ}
  {F : Configuration N → ℝ} {L : Set (Configuration N)} {i j : Fin N}

def shifted (n : ℕ) (V W : Configuration N) := roundBump n (V-W)

theorem shift_smooth (n : ℕ) (V : Configuration N) : ContDiff ℝ ∞ (shifted n V) :=
  (roundBump_smooth n).comp (contDiff_const.sub contDiff_id)

theorem shift_support (hv : W ∈ tsupport (shifted n V)) : ‖V-W‖ ≤ 1 / ((n : ℝ) + 1) := by
  rw [← dist_eq_norm,dist_comm,← mem_closedBall]
  refine closure_minimal ?_ isClosed_closedBall hv
  intro X hx
  have ht : V-X ∈ tsupport (roundBump n) := subset_tsupport _ hx
  have he := roundBump_tsupport n ht
  rw [mem_closedBall,dist_zero_right] at he
  rwa [mem_closedBall,dist_comm,dist_eq_norm]

theorem shift_compact (n : ℕ) (V : Configuration N) : HasCompactSupport (shifted n V) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall V (1 / ((n : ℝ) + 1))) ?_
  intro W hw
  rw [mem_closedBall,dist_comm,dist_eq_norm]
  exact shift_support (subset_tsupport _ hw)

def dKernel (i j : Fin N) (k : Fin 3) (n : ℕ) (V W : Configuration N) :=
  angular (fun U => roundBump n (U-W)) i j k V

theorem dKernel_eq (i j : Fin N) (k : Fin 3) (n : ℕ) (V W : Configuration N) :
    dKernel i j k n V W = -angular (shifted n V) i j k W :=
  angular_translate ((roundBump_smooth n).differentiable (by simp))
    (particleGradient_roundBump n) i j k V W

theorem dKernel_zero (h : W ∉ tsupport (shifted n V)) (i j : Fin N) (k : Fin 3) :
    dKernel i j k n V W = 0 := by
  rw [dKernel_eq,angular_eq_inner,particleGradient_zero_outside h,
    particleGradient_zero_outside h,sub_zero,inner_zero_left,neg_zero]

theorem dKernel_inner (i j : Fin N) (k : Fin 3) (n : ℕ) (V W : Configuration N) :
    dKernel i j k n V W = ⟪particleGradient (roundBump n) i (V-W) -
      particleGradient (roundBump n) j (V-W),field i j k V⟫_ℝ := by
  have hd := (roundBump_smooth (N := N) n).differentiable (by simp)
  rw [dKernel,left_D hd,Bernstein.D,direction_apply,map_sub,inner_sub_left,
    particleGradient_eq (hd _),particleGradient_eq (hd _),
    InnerProductSpace.toDual_symm_apply,InnerProductSpace.toDual_symm_apply]
  rfl

def errorKernel (i j : Fin N) (k : Fin 3) (n : ℕ) (V W : Configuration N) :=
  dKernel i j k n V W * (coeff i j W - coeff i j V)

theorem error_integral (hL : IsCompact L) (hs : ∀ W ∈ L, Function.Injective W)
    (hij : i ≠ j) (hi : Integrable F) (k : Fin 3)
    (hb : ∀ W, ‖V-W‖ ≤ 1 / ((n : ℝ) + 1) → W ∈ L) :
    angularError L F i j k n V = ∫ W, errorKernel i j k n V W * F W := by
  have hg := integrable_indicator hL hs hij hi
  change angular (roundMollify n (L.indicator fun W => coeff i j W * F W)) i j k V -
    coeff i j V * angular (roundMollify n F) i j k V = _
  rw [angular_roundMollify hg,angular_roundMollify hi, ← integral_const_mul,
    ← integral_sub (integrable_angular_roundMollify hg n i j k V)
      ((integrable_angular_roundMollify hi n i j k V).const_mul _)]
  apply integral_congr_ae
  filter_upwards with W
  change dKernel i j k n V W * L.indicator _ W - coeff i j V *
    (dKernel i j k n V W * F W) = _
  by_cases h : W ∈ tsupport (shifted n V)
  · rw [indicator_of_mem (hb W (shift_support h))]
    unfold errorKernel
    ring
  · simp [errorKernel,dKernel_zero h]

end FengWangKac.KacRoundError
