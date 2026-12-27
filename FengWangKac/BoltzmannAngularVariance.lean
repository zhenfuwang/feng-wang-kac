import FengWangKac.BoltzmannAngularLaw
import FengWangKac.BoltzmannHardSphereKernel
import FengWangKac.BoltzmannReflection

/-! # Second angular moment and invariance under all rotations fixing the axis -/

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

def Angular.variance (b : Angular) := b.betaTwo / b.mass

theorem Angular.Cutoff.variance_pos (hb : b.Cutoff) : 0 < b.variance :=
  div_pos b.second_pos hb.mass_pos

theorem Angular.Cutoff.variance_le (hb : b.Cutoff) : b.variance ≤ 1 :=
  (div_le_one hb.mass_pos).mpr hb.mass_bound

theorem Angular.Cutoff.mass_variance (hb : b.Cutoff) : b.mass * b.variance = b.betaTwo :=
  mul_div_cancel₀ _ hb.mass_pos.ne'

theorem angle_turn (hb : b.Cutoff) (R : Orthogonal) (hr : R (e : Velocity) = d)
    (F : Direction → E) :
    (∫ σ, F (turn R σ) ∂angleLaw b e) = ∫ σ, F σ ∂angleLaw b d := by
  rw [integral_angleLaw hb,integral_angleLaw hb,← (turn_preserving R).integral_comp'
    (fun σ => angleDensity b d σ • F σ)]
  simp only [angleDensity,dot_turn R hr]

theorem angle_mirror (hb : b.Cutoff) (e : Direction) (F : Direction → E) :
    (∫ σ, F (mirror e σ) ∂angleLaw b e) = ∫ σ, F σ ∂angleLaw b e := by
  rw [integral_angleLaw hb,integral_angleLaw hb,← (mirror_preserving e).integral_comp'
    (fun σ => angleDensity b e σ • F σ)]
  simp only [angleDensity,dot_mirror]

omit [NormedSpace ℝ E] in
theorem angle_integrable (hb : b.Cutoff) (e : Direction) {F : Direction → E}
    (hf : Continuous F) : Integrable F (angleLaw b e) := by
  haveI := angleLaw_prob hb e
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem continuous_dot (e : Direction) : Continuous (dot e) :=
  continuous_const.inner (𝕜 := ℝ) continuous_subtype_val

theorem angle_variance (hb : b.Cutoff) (e : Direction) :
    (∫ σ, 1-dot e σ^2 ∂angleLaw b e) = b.variance := by
  apply mul_left_cancel₀ hb.mass_pos.ne'
  rw [hb.mass_variance,← smul_eq_mul,scaled_angleLaw hb,← b.second_integral e]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

theorem angle_parallel (hb : b.Cutoff) (e : Direction) :
    (∫ σ, dot e σ^2 ∂angleLaw b e) = 1-b.variance := by
  haveI := angleLaw_prob hb e
  have he := angle_variance hb e
  rw [integral_sub (integrable_const _) (angle_integrable hb e ((continuous_dot e).pow 2)),
    show (∫ _ : Direction, (1:ℝ) ∂angleLaw b e) = 1 by simp] at he
  linarith

theorem angle_perpendicular_eq (hb : b.Cutoff) (hd : dot d e = 0) (he : dot e' e = 0) :
    (∫ σ, dot d σ^2 ∂angleLaw b e) = ∫ σ, dot e' σ^2 ∂angleLaw b e := by
  let R : Orthogonal :=
    (Submodule.span ℝ {((d:Velocity)-(e':Velocity))})ᗮ.reflection
  have hr : R (d : Velocity) = e' :=
    Submodule.reflection_sub ((unit_norm d).trans (unit_norm e').symm)
  have hf : R (e : Velocity) = e := by
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right,inner_sub_left]
    exact sub_eq_zero.mpr (hd.trans he.symm)
  rw [← angle_turn hb R hf (fun σ => dot e' σ^2)]
  simp only [dot_turn R hr]

end FengWangKac.Boltzmann
