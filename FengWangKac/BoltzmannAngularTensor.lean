import FengWangKac.BoltzmannTransverseVariance

/-! # The angular second moment tensor evaluated on any vector -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p q : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open Sums
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}

def transverse (v : Velocity) (e : Direction) := v - projected v e • (e : Velocity)

theorem transverse_orthogonal (v : Velocity) (e : Direction) :
    projected (transverse v e) e = 0 := by
  simp [transverse,projected,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]

theorem transverse_norm (v : Velocity) (e : Direction) :
    ‖transverse v e‖^2 = ‖v‖^2 - projected v e^2 := by
  rw [transverse,norm_sub_sq_real,real_inner_smul_right,norm_smul,unit_norm,mul_one,
    Real.norm_eq_abs,sq_abs,projected]
  ring

theorem abs_projected (v : Velocity) (e : Direction) : |projected v e| ≤ ‖v‖ := by
  simpa only [projected,unit_norm,mul_one] using abs_real_inner_le_norm v (e : Velocity)

theorem projected_mirror (v : Velocity) (e σ : Direction) :
    projected v (mirror e σ)^2 + projected v σ^2 =
      2*(projected v e^2 * dot e σ^2 + projected (transverse v e) σ^2) := by
  unfold transverse projected
  rw [mirror_vec,inner_sub_right,real_inner_smul_right,inner_sub_left,real_inner_smul_left]
  unfold dot
  ring

theorem projected_second (hb : b.Cutoff) (v : Velocity) (e : Direction) :
    (∫ σ, projected v σ^2 ∂angleLaw b e) =
      (1-b.variance)*projected v e^2 + b.variance/2*(‖v‖^2-projected v e^2) := by
  haveI := angleLaw_prob hb e
  have hm : Integrable (fun σ => projected v (mirror e σ)^2) (angleLaw b e) := by
    have he : Measurable (projected v) :=
      (continuous_const.inner (𝕜 := ℝ) continuous_subtype_val).measurable
    refine Integrable.of_bound ((he.comp (mirror e).measurable).pow_const 2).aestronglyMeasurable
      (‖v‖^2) (ae_of_all _ fun σ => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_projected _ _) _
  have hi := (angle_integrable hb e ((continuous_dot e).pow 2)).const_mul (projected v e^2)
  have hs := integral_add hm (projected_integrable hb e v)
  simp only [projected_mirror,integral_const_mul,
    integral_add hi (projected_integrable hb e (transverse v e)),
    transverse_second hb (transverse_orthogonal v e),angle_parallel hb,transverse_norm] at hs
  rw [angle_mirror hb e (fun σ => projected v σ^2)] at hs
  linarith

end FengWangKac.Boltzmann
