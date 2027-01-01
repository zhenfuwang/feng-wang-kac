import FengWangKac.BoltzmannScorePowerOrientation

/-! # Coercivity along a short forward arc of the collision sphere -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace ScorePower
open Appendix.ClassicalUpgrade hiding sample
open Fisher Fisher.LocalCap Appendix.Regularized Appendix.Regularized.Transport
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x y z ξ ζ h : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i j k : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y H N Z G E Q p q θ c₀ A₀ R₀ L₀ : ℝ}
variable {J J' : Spin} {V W : Frame} {e e' σ : Direction}
variable {F : Spin → ℝ} {ψ : ℝ → ℝ} {P₀ : ℝ → Spin → ℝ}
open LocalMass.Interior.Bootstrap.Flow

def magnitude (f : Velocity → ℝ) (x : Velocity) := ‖logGradient f x‖

def defect (f : Velocity → ℝ) (x : Velocity) (s : ℝ) (J : Spin) :=
  ‖logGradient f x - logGradient f (x + kick s J)‖^2

theorem defect_cont (hf : LogSlice f c C a A L) (x : Velocity) :
    Continuous (Function.uncurry (defect f x)) :=
  ((continuous_const.sub ((logGradient_cont hf).comp
    (continuous_const.add (continuous_kick continuous_fst continuous_snd)))).norm.pow 2)

theorem speed (hJ : ‖partner x J‖ ≤ 4) : |J.1| ≤ 5 * bracket x := by
  have h := norm_sub_le x (partner x J)
  rw [partner,sub_sub_cancel,spoke_norm] at h
  unfold partner at hJ
  linarith only [h,hJ,norm_le_bracket x,bracket_ge_one x]

theorem displacement (hJ : ‖partner x J‖ ≤ 4) (hs : 0 ≤ s)
    (h : s * bracket x ≤ 1/32) : ‖kick s J‖ ≤ 1 := by
  rw [kick_norm]
  have ht : |sin (s/2)| ≤ s := abs_sin_le_abs.trans (by rw [abs_of_nonneg (by positivity)]; linarith)
  linarith only [mul_le_mul ht (speed hJ) (abs_nonneg _) hs,h]

theorem tangent_error (hs : 0 ≤ s) (J : Spin) :
    ‖spoke J (s+π/2) - spinTangent J‖ ≤ |J.1| * s := by
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t (_ : t ∈ (univ : Set ℝ)) => (spoke_derivative J t).hasDerivWithinAt)
    (fun t _ => (spoke_norm J (t+π/2)).le) (convex_univ : Convex ℝ (univ : Set ℝ))
    (mem_univ (π/2)) (mem_univ (s+π/2))
  simpa only [add_sub_cancel_right,Real.norm_eq_abs,abs_of_nonneg hs,spinTangent] using hh

def along (f : Velocity → ℝ) (x : Velocity) (J : Spin) (s : ℝ) :=
  ⟪logGradient f (x+kick s J), (2:ℝ)⁻¹ • spoke J (s+π/2)⟫_ℝ

theorem forward (hJ : ‖partner x J‖ ≤ 4) (hs : 0 ≤ s)
    (h : s * bracket x ≤ 1/32)
    (ht : magnitude f x ≤ ⟪logGradient f x,spinTangent J⟫_ℝ) :
    magnitude f x ^ 2 / 8 ≤
      magnitude f x * along f x J s + 32 * bracket x ^ 2 * defect f x s J := by
  let z := logGradient f x
  let y := logGradient f (x+kick s J)
  let u := spoke J (s+π/2)
  have h₁ : ⟪z,spinTangent J-u⟫_ℝ ≤ ‖z‖*(1/4) := by
    refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [norm_sub_rev]
    exact (tangent_error hs J).trans (by
      linarith only [h,mul_le_mul_of_nonneg_right (speed hJ) hs])
  have h₂ : ⟪z-y,u⟫_ℝ ≤ ‖z-y‖*(5*bracket x) :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((spoke_norm J _).trans_le (speed hJ)) (norm_nonneg _))
  rw [inner_sub_right] at h₁
  rw [inner_sub_left] at h₂
  change ‖z‖ ≤ ⟪z,spinTangent J⟫_ℝ at ht
  change ‖z‖^2 / 8 ≤ ‖z‖ * ⟪y,(2:ℝ)⁻¹ • u⟫_ℝ + 32 * bracket x ^ 2 * ‖z-y‖^2
  rw [real_inner_smul_right]
  have hh : 3*‖z‖/4 ≤ ⟪y,u⟫_ℝ + ‖z-y‖*(5*bracket x) := by linarith
  linarith only [mul_le_mul_of_nonneg_left hh (norm_nonneg z),
    sq_nonneg (‖z‖ - 5*bracket x*‖z-y‖),sq_nonneg (bracket x*‖z-y‖)]

end ScorePower
end FengWangKac.Boltzmann.Continuation.Viscosity
