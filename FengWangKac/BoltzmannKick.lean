import FengWangKac.BoltzmannSampling

/-! # The collision displacement and its half-angle decomposition -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Boltzmann

variable {b : Angular} {ε γ ν θ s t r c a L C T R D m M : ℝ}
variable {σ τ ω e d : Direction} {v w y z : Velocity} {p : Pair}
variable {f g h : Velocity → ℝ} {β : ℝ → ℝ}

variable {x : Spin}

def partner (v : Velocity) (x : Spin) := v - spoke x 0

def kick (s : ℝ) (x : Spin) := (2:ℝ)⁻¹ • (spoke x s - spoke x 0)

def spinTangent (x : Spin) := spoke x (π/2)

theorem draw_partner (v : Velocity) (s : ℝ) (x : Spin) :
    (draw v s x).1 = partner v x := by
  rw [partner,show spoke x 0 = x.1 • (rotate x.2 pole : Velocity) from spoke_zero _ _]
  rfl

theorem draw_outgoing (v : Velocity) (s : ℝ) (hx : 0 < x.1) :
    outgoing (v,(draw v s x).1) (draw v s x).2 =
      (v + kick s x,partner v x - kick s x) := by
  have hr : speed (v,partner v x) = x.1 := by
    change ‖v - (v - spoke x 0)‖ = _
    rw [sub_sub_cancel,spoke_norm,abs_of_pos hx]
  have he : x.1 • ((draw v s x).2 : Velocity) = spoke x s := rfl
  rw [draw_partner,outgoing,hr,he]
  unfold assemble center partner kick
  exact Prod.ext (by dsimp; module) (by dsimp; module)

theorem spoke_derivative (x : Spin) (s : ℝ) :
    HasDerivAt (spoke x) (spoke x (s+π/2)) s := by
  exact (((frameMap x.2).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    s (circle_derivative s)).const_smul x.1)

theorem kick_derivative (x : Spin) (s : ℝ) :
    HasDerivAt (fun t => kick t x) ((2:ℝ)⁻¹ • spoke x (s+π/2)) s :=
  ((spoke_derivative x s).sub_const (spoke x 0)).const_smul ((2:ℝ)⁻¹)

theorem circle_half (s : ℝ) :
    (2:ℝ)⁻¹ • (circle s - circle 0) = sin (s/2) • circle (s/2 + π/2) := by
  have hc : cos s = 1 - 2*sin (s/2)^2 := by
    have h := cos_two_mul' (s/2)
    rw [mul_div_cancel₀ s (by norm_num : (2:ℝ) ≠ 0)] at h
    linarith [sin_sq_add_cos_sq (s/2)]
  have hs : sin s = 2*sin (s/2)*cos (s/2) := by
    have h := sin_two_mul (s/2)
    rwa [mul_div_cancel₀ s (by norm_num : (2:ℝ) ≠ 0)] at h
  rw [circle_zero]
  simp only [circle,cos_add_pi_div_two,sin_add_pi_div_two,hc,hs]
  module

theorem circle_mid (s : ℝ) :
    circle 0 + sin (s/2) • circle (s/2+π/2) = cos (s/2) • circle (s/2) := by
  rw [circle_zero]
  simp only [circle,cos_add_pi_div_two,sin_add_pi_div_two,smul_add,smul_smul]
  have h : sin (s/2) * -sin (s/2) = cos (s/2)*cos (s/2) - 1 := by
    nlinarith [sin_sq_add_cos_sq (s/2)]
  rw [h]
  module

theorem kick_half (s : ℝ) (x : Spin) :
    kick s x = sin (s/2) • spoke x (s/2+π/2) := by
  have h := congrArg (fun v => x.1 • frameMap x.2 v) (circle_half s)
  simp only [map_smul,map_sub] at h
  rw [kick,spoke,spoke,spoke,smul_comm (sin _),← h]
  module

theorem partner_half (v : Velocity) (s : ℝ) (x : Spin) :
    partner v x - kick s x = v - cos (s/2) • spoke x (s/2) := by
  rw [partner,kick_half,sub_sub]
  congr 1
  unfold spoke
  rw [smul_comm (sin _),← smul_add,← map_smul,← map_add,circle_mid,map_smul,smul_comm]

theorem kick_norm (s : ℝ) (x : Spin) : ‖kick s x‖ = |sin (s/2)| * |x.1| := by
  rw [kick_half,norm_smul,spoke_norm,Real.norm_eq_abs]

end FengWangKac.Boltzmann
