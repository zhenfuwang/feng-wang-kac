import FengWangKac.BoltzmannFramePair

/-! # The great circle through a fixed orthonormal pair -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Boltzmann

variable {b : Angular} {ε γ ν θ s t r c a L C T R D m M : ℝ}
variable {σ τ ω e d : Direction} {v w y z : Velocity} {p : Pair}
variable {f g h : Velocity → ℝ} {β : ℝ → ℝ}

def equator : Direction := ⟨EuclideanSpace.single 1 1,by simp⟩

theorem pole_equator : dot pole equator = 0 := by
  simp [dot,pole,equator,EuclideanSpace.inner_single_left,EuclideanSpace.single_apply]

def circle (s : ℝ) : Velocity := cos s • (pole : Velocity) + sin s • (equator : Velocity)

theorem circle_derivative (s : ℝ) : HasDerivAt circle (circle (s+π/2)) s := by
  simpa [circle,Real.cos_add_pi_div_two,Real.sin_add_pi_div_two] using
    (((hasDerivAt_cos s).smul_const (pole : Velocity)).add
      ((hasDerivAt_sin s).smul_const (equator : Velocity)))

theorem circle_continuous : Continuous circle :=
  continuous_iff_continuousAt.mpr fun s => (circle_derivative s).continuousAt

@[simp] theorem circle_zero : circle 0 = (pole : Velocity) := by simp [circle]

theorem circle_inner (s t : ℝ) : ⟪circle s,circle t⟫_ℝ = cos (s-t) := by
  have h : ⟪(pole : Velocity),(equator : Velocity)⟫_ℝ = 0 := pole_equator
  have h' := (real_inner_comm _ _).trans h
  simp only [circle,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    h,h',real_inner_self_eq_norm_sq,unit_norm,Real.cos_sub]
  ring

@[simp] theorem circle_norm (s : ℝ) : ‖circle s‖ = 1 := by
  have h := circle_inner s s
  rw [real_inner_self_eq_norm_sq,sub_self,cos_zero] at h
  nlinarith [norm_nonneg (circle s)]

def meridian (s : ℝ) : Direction := ⟨circle s,by simp⟩

theorem meridian_continuous : Continuous meridian := circle_continuous.subtype_mk _

@[simp] theorem dot_meridian (s : ℝ) : dot pole (meridian s) = cos s := by
  change ⟪(pole : Velocity),circle s⟫_ℝ = cos s
  rw [← circle_zero,circle_inner,zero_sub,cos_neg]

theorem dot_meridian_angle (σ τ : Direction) :
    dot pole (meridian (arccos (dot σ τ))) = dot σ τ := by
  rw [dot_meridian]
  exact Real.cos_arccos (abs_le.mp (abs_dot σ τ)).1 (abs_le.mp (abs_dot σ τ)).2

theorem circle_orthogonal (s : ℝ) : ⟪circle s,circle (s+π/2)⟫_ℝ = 0 := by
  rw [circle_inner,show s-(s+π/2) = -(π/2) by ring,cos_neg,cos_pi_div_two]

end FengWangKac.Boltzmann
