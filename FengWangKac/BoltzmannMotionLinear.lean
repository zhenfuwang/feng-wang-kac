import FengWangKac.BoltzmannArcDerivative

/-! # Separate the odd component of the mixed first variation -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Boltzmann

variable {b : Angular} {ε γ ν θ s t r c a L C T R m M : ℝ}
variable {σ τ ω e d : Direction} {v w y z : Velocity} {p : Pair}
variable {f g h : Velocity → ℝ} {β : ℝ → ℝ}

open Sums Higher HigherBernstein Bernstein
open scoped ContDiff

variable {P A B : Velocity → ℝ} {I J K : Word} {i j : Fin 3}
variable {n k : ℕ} {x : Spin} {L₀ K₀ Λ : ℝ}

def sideways (s : ℝ) (x : Spin) := (sin s/2) • spinTangent x

def motionLinear (P A B : Velocity → ℝ) (v : Velocity) (s : ℝ) (x : Spin) :=
  P (partner v x) * B (partner v x) * fderiv ℝ A v (sideways s x)

def mixedResidual (P A B : Velocity → ℝ) (v : Velocity) (s : ℝ) (x : Spin) :=
  motion P A B v s x - motionLinear P A B v s x

theorem kick_sideways (s : ℝ) (x : Spin) :
    kick s x - sideways s x = ((cos s - 1)/2) • spoke x 0 := by
  have he : circle (π/2) = (equator : Velocity) := by simp [circle]
  unfold kick sideways spinTangent spoke
  rw [he,circle_zero,circle,map_add,map_smul,map_smul]
  module

theorem FoldAngle.sideways_bound (hs : FoldAngle s) (x : Spin) :
    ‖sideways s x‖ ≤ |x.1| := by
  rw [sideways,spinTangent,norm_smul,Real.norm_of_nonneg (div_nonneg hs.sin_nonneg zero_le_two),spoke_norm]
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [Real.sin_le_one s])

theorem FoldAngle.radial_bound (hs : FoldAngle s) (x : Spin) :
    ‖kick s x - sideways s x‖ ≤ sin s ^ 2 * |x.1| := by
  rw [kick_sideways,norm_smul,Real.norm_eq_abs,spoke_norm,abs_of_nonpos
    (show (cos s - 1)/2 ≤ 0 by linarith [Real.cos_le_one s])]
  exact mul_le_mul_of_nonneg_right (by linarith [hs.defect,sq_nonneg (sin s)]) (abs_nonneg _)

theorem motionLinear_zero (γ : ℝ) (hP : Continuous P) (hB : Continuous B)
    (A : Velocity → ℝ) (v : Velocity) (s : ℝ) :
    (∫ x, motionLinear P A B v s x ∂spinLaw γ) = 0 := by
  obtain ⟨T,hT,h₁,h₂⟩ := transverse_flip γ
  have hc : Continuous (motionLinear P A B v s) := by
    unfold motionLinear sideways spinTangent
    fun_prop
  have h := integral_preserving hT hc.aestronglyMeasurable
  have he (x) : motionLinear P A B v s (T x) = -motionLinear P A B v s x := by
    simp only [motionLinear,sideways,h₁,h₂,smul_neg,map_neg,mul_neg]
  simp only [he,integral_neg] at h
  linarith

def spinMajor (a : ℝ) (v : Velocity) (x : Spin) := spinWeight x * veil a (partner v x)

theorem spinMajor_nonneg (a : ℝ) (v : Velocity) (x : Spin) : 0 ≤ spinMajor a v x :=
  mul_nonneg (zero_le_one.trans (spinWeight_one _)) (veil_pos _ _).le

theorem factor_weight (hP : FactorBounds P a Λ) (v : Velocity) (x : Spin)
    {r : ℝ} (hr : r ≤ spinWeight x) :
    |P (partner v x)| * r ≤ Λ * spinMajor a v x := by
  refine (mul_le_mul_of_nonneg_left hr (abs_nonneg _)).trans
    ((mul_le_mul_of_nonneg_right (hP.bound _) (zero_le_one.trans (spinWeight_one _))).trans_eq ?_)
  unfold spinMajor
  ring

theorem FirstBound.action (hA : FirstBound A L) (v z : Velocity) :
    |fderiv ℝ A v z| ≤ L * ‖z‖ := by
  rw [← Real.norm_eq_abs]
  exact ((fderiv ℝ A v).le_opNorm z).trans
    (mul_le_mul_of_nonneg_right (hA.first _) (norm_nonneg _))

theorem motionLinear_bound (hs : FoldAngle s) (hP : FactorBounds P a Λ)
    (hA : FirstBound A L) (hB : SupBound B L) (v : Velocity) (x : Spin) :
    |motionLinear P A B v s x| ≤ Λ*L^2 * spinMajor a v x := by
  rw [motionLinear,abs_mul,abs_mul]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (hB.bound _) (abs_nonneg _))
    ((hA.action _ _).trans (mul_le_mul_of_nonneg_left (hs.sideways_bound _) hA.nonneg))
      (abs_nonneg _) (mul_nonneg (abs_nonneg _) hA.nonneg)).trans ?_
  have he := mul_le_mul_of_nonneg_right (factor_weight hP v x (spinWeight_abs x)) (sq_nonneg L)
  linarith only [he]

end FengWangKac.Boltzmann
