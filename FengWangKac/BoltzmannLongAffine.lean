import FengWangKac.BoltzmannLongNormalize

/-! # Gaussian bounds and derivative transport under velocity normalization -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace LongTime
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}

theorem affine_gaussians (hf : TwoGaussians f c C a A) (hr : 0 < r) (w : Velocity) :
    TwoGaussians (rescale w r f) (r^3*(c*exp (-2*A*‖w‖^2))) (r^3*(C*exp (a*‖w‖^2)))
      (a/2*r^2) (2*A*r^2) := by
  have hl := shifted_bounds hf.lower_pos hf.exponent (-w)
  have hu := shifted_bounds hf.upper_pos hf.decay (-w)
  have hc := hf.lower_pos
  have hC := hf.upper_pos
  have ha := hf.decay
  have hA := hf.exponent
  have he (d D : ℝ) (v : Velocity) : bell (r^3*d) (D*r^2) v = r^3 * bell d D (r • v) := by
    rw [bell,bell,mul_assoc,norm_smul,Real.norm_of_nonneg hr.le,mul_pow]
    rw [show -(D*r^2)*‖v‖^2 = -D*(r^2*‖v‖^2) by ring]
  refine ⟨by positivity,by positivity,by positivity,by positivity,fun v => ?_,fun v => ?_⟩
  · have hh := hl.lower (r • v)
    rw [norm_neg,sub_neg_eq_add,add_comm] at hh
    rw [he]
    exact mul_le_mul_of_nonneg_left (hh.trans (hf.lower _)) (by positivity)
  have hh := hu.upper (r • v)
  rw [norm_neg,sub_neg_eq_add,add_comm] at hh
  rw [he]
  exact mul_le_mul_of_nonneg_left ((hf.upper _).trans hh) (by positivity)

def affineFactor (w : Velocity) (r : ℝ) := 1+‖w‖+r

theorem affine_one (w : Velocity) (hr : 0 < r) : 1 ≤ affineFactor w r := by
  unfold affineFactor
  linarith [norm_nonneg w]

theorem affine_bracket (w v : Velocity) (hr : 0 < r) :
    bracket (affineVelocity w r v) ≤ affineFactor w r * bracket v := by
  have he (y : Velocity) : bracket y ≤ 1 + ‖y‖ := by
    rw [← sq_le_sq₀ (bracket_pos _).le (by positivity),bracket_sq]
    linarith [norm_nonneg y]
  have hh := norm_add_le w (r • v)
  rw [norm_smul,Real.norm_of_nonneg hr.le] at hh
  refine (he _).trans ?_
  unfold affineVelocity affineFactor
  linarith only [hh,mul_le_mul_of_nonneg_left (bracket_ge_one v)
    (by positivity : 0 ≤ 1+‖w‖),mul_le_mul_of_nonneg_left (norm_le_bracket v) hr.le]

theorem affine_log (hf : LogSlice f c C a A L) (hr : 0 < r) (w v : Velocity) :
    HasFDerivAt (logDensity (rescale w r f))
      (r • fderiv ℝ (logDensity f) (affineVelocity w r v)) v := by
  have he : logDensity (rescale w r f) =
      fun z => log (r^3) + logDensity f (affineVelocity w r z) :=
    funext fun z => log_mul (by positivity) (hf.density.pos _).ne'
  rw [he]
  have hd := ((hf.logControl.diff (affineVelocity w r v)).hasFDerivAt.comp v
    (((hasFDerivAt_id (𝕜 := ℝ) v).fun_const_smul r).const_add w)).const_add (log (r^3))
  convert hd using 1
  ext y
  simp

end LongTime

end FengWangKac.Boltzmann
