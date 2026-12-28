import FengWangKac.LandauStageTrajectory

/-! # A widening supersolution under a time-local equation -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V S : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {σ₀ : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Stage
open Cut
variable {Z : Extraction a B T f}

namespace Flow
open MomentGrowth UpperBarrier

theorem weighted_time (h : Flow S u σ) (k : ℝ) {t : ℝ} (ht : 0 < t) (v : Velocity) :
    HasDerivAt (fun s => UpperBarrier.weighted k u s v)
      (exp (-k * t) * (-k) * u t v + exp (-k * t) * deriv (fun s => u s v) t) t := by
  simpa only [mul_one] using
    (((hasDerivAt_id' t).const_mul (-k)).exp.mul (h.time t ht v).hasDerivAt)

theorem weighted_residual (h : Flow S u σ) (k : ℝ) {t : ℝ} (ht : 0 < t) (hts : t ≤ S)
    (v : Velocity) :
    deriv (fun s => UpperBarrier.weighted k u s v) t - frameLaplacian (σ t v) (UpperBarrier.weighted k u t) v =
      UpperBarrier.weighted k u t v * (8 * π * u t v - k) := by
  have hl : frameLaplacian (σ t v) (UpperBarrier.weighted k u t) v =
      exp (-k * t) * frameLaplacian (σ t v) (u t) v := by
    simp only [frameLaplacian, UpperBarrier.weighted, directionalSecond, deriv_const_mul_field', Finset.mul_sum]
  rw [(weighted_time h k ht v).deriv, hl, h.equation t ht hts v, UpperBarrier.weighted]
  ring

private theorem penalized_until (h : Flow S u σ)
    (hK : 0 < K) (hL : 0 < L) (hC : 0 < C) (hε : 0 < ε)
    (hb : ∀ t, 0 ≤ t → t ≤ S → ∀ v, u t v ≤ K)
    (hi : ∀ v, u 0 v ≤ L * exp (-‖v‖ ^ 2 / L))
    (hc : ∀ t, 0 < t → t ≤ S → ∀ v p, frameQuadratic (σ t v) p ≤ C * ‖p‖ ^ 2) :
    ∀ t, 0 ≤ t → t ≤ S → ∀ v, UpperBarrier.weighted (decay K C) u t v ≤ perturbed L C ε t v := by
  let k := decay K C
  have hk : 0 < k := by unfold k decay; positivity
  have he : Continuous (fun z : ℝ × Velocity => exp (-k * z.1)) := by fun_prop
  have hw : ContinuousOn (Function.uncurry (UpperBarrier.weighted k u)) (Ici 0 ×ˢ univ) :=
    he.continuousOn.mul h.continuous
  refine parabolic_comparison_until σ (hw.sub (perturbed_continuous hL hC ε))
    (fun t ht => contDiff_const.mul (h.space t ht))
    (fun t _ => perturbed_smooth L C ε t)
    (fun t ht v => (weighted_time h k ht v).differentiableAt)
    (fun t ht v => ((widening_time hL hC ht v).add_const (ε * (1 + ‖v‖ ^ 2))).differentiableAt)
    ?_ ?_ ?_
  · intro v
    rw [UpperBarrier.weighted,perturbed,widening_eq,mul_zero,exp_zero,one_mul,beta,mul_zero,add_zero]
    rw [show -L⁻¹ * ‖v‖ ^ 2 = -‖v‖ ^ 2 / L by ring]
    exact (hi v).trans (le_add_of_nonneg_right (by positivity))
  · intro T _ hTS δ hδ
    refine ⟨√(K/ε),fun t ht v hv => (sub_nonpos.mpr ?_).trans hδ.le⟩
    have h₀ : exp (-k * t) ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) ht.1)
    have h₁ : K ≤ ε * ‖v‖ ^ 2 := (div_le_iff₀' hε).mp (sqrt_le_iff.mp hv).2
    refine (mul_le_of_le_one_left (h.nonneg t ht.1 v) h₀).trans ((hb t ht.1 (ht.2.trans hTS) v).trans ?_)
    rw [perturbed,widening_eq]
    exact le_add_of_nonneg_of_le (by positivity) (h₁.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left zero_le_one) hε.le))
  · intro t ht hts v hv
    have htr : frameTrace (σ t v) ≤ 3 * C := by
      rw [frameTrace_eq_sum_basis]
      calc
        _ ≤ ∑ _ : Fin 3, C := Finset.sum_le_sum fun i _ => by
          simpa using hc t ht hts v (EuclideanSpace.single i 1)
        _ = _ := by simp
    have hr : 8 * π * u t v - k < -(6 * C) := by
      unfold k decay
      linarith only [mul_le_mul_of_nonneg_left (hb t ht.le hts v) (by positivity : 0 ≤ 8 * π)]
    have hv' : ε < UpperBarrier.weighted k u t v := by
      refine lt_of_le_of_lt ?_ hv
      rw [perturbed,widening_eq]
      exact le_add_of_nonneg_of_le (by positivity) (le_mul_of_one_le_right hε.le
        (le_add_of_nonneg_right (sq_nonneg _)))
    rw [weighted_residual h k ht hts v]
    refine lt_of_lt_of_le ?_ (perturbed_residual hL hC ht v _ (hc t ht hts v v) ε)
    refine (mul_lt_mul_of_pos_left hr (hε.trans hv')).trans ?_
    linarith only [mul_lt_mul_of_pos_right hv' hC,mul_le_mul_of_nonneg_left htr hε.le]

theorem widening_bound_until (h : Flow S u σ) (hK : 0 < K)
    (hL : 0 < L) (hC : 0 < C) (hb : ∀ t, 0 ≤ t → t ≤ S → ∀ v, u t v ≤ K)
    (hi : ∀ v, u 0 v ≤ L * exp (-‖v‖ ^ 2 / L))
    (hc : ∀ t, 0 < t → t ≤ S → ∀ v p, frameQuadratic (σ t v) p ≤ C * ‖p‖ ^ 2)
    (t : ℝ) (ht : 0 ≤ t) (hts : t ≤ S) (v : Velocity) :
    u t v ≤ exp (decay K C * t) * (L * exp (-beta L C t * ‖v‖ ^ 2)) := by
  rw [← widening_eq,← inv_mul_le_iff₀ (exp_pos _),← exp_neg,← neg_mul]
  by_contra! hgap
  let d := UpperBarrier.weighted (decay K C) u t v - widening L C t v
  have hd : 0 < d := sub_pos.mpr hgap
  let ε := d / (2 * (1 + ‖v‖ ^ 2))
  have hε : 0 < ε := by unfold ε; positivity
  have he := penalized_until h hK hL hC hε hb hi hc t ht hts v
  rw [perturbed,show ε * (1 + ‖v‖ ^ 2) = d / 2 by unfold ε; field_simp] at he
  unfold d at he hd
  linarith only [he,hd]

end Flow

end Stage

end Landau

end FengWangKac
