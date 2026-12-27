import FengWangKac.BoltzmannTiltKernel

/-! # Transferring local likelihood ratios to the matching kernel -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R D K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H P Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}
open Sums Sharp.Rosenthal
variable {M d₀ B₁ θ : ℝ} {F G : Configuration n → ℝ}

namespace Tilt

structure Controlled (Q : Pair → ℝ) (R L B : ℝ) : Prop where
  radius : 1 ≤ R
  slope : 0 < L
  tail : ∀ v x, 2*R < ‖x‖ → Q (v,x) ≤ B
  compare : ∀ v x y, ‖x‖ ≤ 2*R → ‖y‖ ≤ 2*R →
    Q (v,x) ≤ exp (L*R*‖x-y‖) * Q (v,y)

variable (h : Law f Q) (hc : Controlled Q R L B)
include h hc

theorem partner_ratio (hx : ‖x‖ ≤ 2*R) (hy : ‖y‖ ≤ 2*R) :
    partner f Q x ≤ exp (L*R*‖x-y‖) * partner f Q y := by
  letI := velocityLaw_prob h.density
  have ht (x : Velocity) : Test (fun v => Q (x,v)) :=
    h.test.comp (measurable_const.prodMk measurable_id)
  rw [partner,partner,← integral_const_mul]
  refine integral_mono ((ht x).integ _) (((ht y).integ _).const_mul _) (fun v => ?_)
  change Q (x,v) ≤ _ * Q (y,v)
  rw [show Q (x,v) = Q (v,x) from h.symm (v,x),show Q (y,v) = Q (v,y) from h.symm (v,y)]
  exact hc.compare v x y hx hy

theorem relative_ratio (hτ : τ ∈ Ico (0:ℝ) 1) (hx : ‖x‖ ≤ 2*R) (hy : ‖y‖ ≤ 2*R) :
    relative f Q τ x ≤ exp (L*R*‖x-y‖) * relative f Q τ y := by
  have hl := hc.slope
  have hr := zero_lt_one.trans_le hc.radius
  rw [relative,relative,mul_add,mul_left_comm _ τ]
  exact add_le_add (le_mul_of_one_le_left (sub_nonneg.mpr hτ.2.le)
    (one_le_exp_iff.mpr (by positivity)))
    (mul_le_mul_of_nonneg_left (partner_ratio h hc hx hy) hτ.1)

theorem joint_ratio (hτ : τ ∈ Ico (0:ℝ) 1) (v : Velocity)
    (hx : ‖x‖ ≤ 2*R) (hy : ‖y‖ ≤ 2*R) :
    joint f Q τ (v,x) ≤ exp (2*L*R*‖x-y‖) * joint f Q τ (v,y) := by
  have he := relative_ratio h hc hτ hy hx
  rw [norm_sub_rev] at he
  have ht := mul_le_mul (hc.compare v x y hx hy) he (h.relative_pos hτ y).le
    (mul_nonneg (exp_pos _).le (h.nonneg _))
  have hv := h.relative_pos hτ v
  have hx' := h.relative_pos hτ x
  have hy' := h.relative_pos hτ y
  simp only [joint]
  rw [show 2*L*R*‖x-y‖ = L*R*‖x-y‖ + L*R*‖x-y‖ by ring,exp_add]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left ht hτ.1]

theorem geometry (hτ : τ ∈ Ico (0:ℝ) 1) (ht : τ ≤ 1/2) (hb : 8*τ*B ≤ 1) (N : ℕ) :
    (h.dimer hτ N).Geometry (2*R) (2*L*R) := by
  have hr := zero_lt_one.trans_le hc.radius
  have hl := hc.slope
  refine ⟨by positivity,by positivity,fun v x hx => ?_,
    fun v _ _ hx hy => joint_ratio h hc hτ v hx hy⟩
  refine (h.joint_le hτ (v,x)).trans ?_
  rw [div_le_iff₀ (pow_pos (sub_pos.mpr hτ.2) 2)]
  nlinarith only [hb,mul_le_mul_of_nonneg_left (hc.tail v x hx) hτ.1,
    pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (by linarith : (1:ℝ)/2 ≤ 1-τ) 2]

end Tilt

end Matching

end FengWangKac.Boltzmann
