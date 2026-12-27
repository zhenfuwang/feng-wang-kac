import FengWangKac.BoltzmannAngularVariance

/-! # The transverse variance is half the second angular moment in dimension three -/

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

theorem perpendicular_axes (e : Direction) :
    ∃ u v : Direction, dot u e = 0 ∧ dot v e = 0 ∧
      ∀ σ, dot e σ^2 + dot u σ^2 + dot v σ^2 = 1 := by
  obtain ⟨R,hR⟩ := move_axis (coordinateAxis 0) e
  let u := turn R (coordinateAxis 1)
  let v := turn R (coordinateAxis 2)
  have hu : R (coordinateAxis 1 : Velocity) = u := rfl
  have hv : R (coordinateAxis 2 : Velocity) = v := rfl
  have hz : turn R (coordinateAxis 0) = e := Subtype.ext hR
  refine ⟨u,v,?_,?_,?_⟩
  · rw [← hz,dot_turn R hu]
    simp [coordinateAxis,dot,EuclideanSpace.inner_single_left]
  · rw [← hz,dot_turn R hv]
    simp [coordinateAxis,dot,EuclideanSpace.inner_single_left]
  intro σ
  obtain ⟨τ,rfl⟩ := (turn R).surjective σ
  rw [dot_turn R hR,dot_turn R hu,dot_turn R hv]
  simpa only [Fin.sum_univ_three] using dot_square_sum τ

theorem angle_perpendicular (hb : b.Cutoff) (hd : dot d e = 0) :
    (∫ σ, dot d σ^2 ∂angleLaw b e) = b.variance/2 := by
  obtain ⟨u,v,hu,hv,hs⟩ := perpendicular_axes e
  have hi (z : Direction) : Integrable (fun σ => dot z σ^2) (angleLaw b e) :=
    angle_integrable hb e ((continuous_dot z).pow 2)
  have he : (∫ σ, dot u σ^2 + dot v σ^2 ∂angleLaw b e) = b.variance := by
    refine Eq.trans ?_ (angle_variance hb e)
    exact integral_congr_ae (ae_of_all _ fun σ => by linarith only [hs σ])
  rw [integral_add (hi u) (hi v),angle_perpendicular_eq hb hu hd,
    angle_perpendicular_eq hb hv hd] at he
  linarith

def projected (v : Velocity) (σ : Direction) := ⟪v,(σ : Velocity)⟫_ℝ

theorem projected_integrable (hb : b.Cutoff) (e : Direction) (v : Velocity) :
    Integrable (fun σ => projected v σ^2) (angleLaw b e) :=
  angle_integrable hb e ((continuous_const.inner (𝕜 := ℝ) continuous_subtype_val).pow 2)

theorem transverse_second (hb : b.Cutoff) (hv : projected v e = 0) :
    (∫ σ, projected v σ^2 ∂angleLaw b e) = ‖v‖^2 * (b.variance/2) := by
  by_cases h : v = 0
  · simp [h,projected]
  let d : Direction := ⟨‖v‖⁻¹ • v,by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩
  have hd : dot d e = 0 := by
    change ⟪‖v‖⁻¹ • v,(e:Velocity)⟫_ℝ = _
    rw [real_inner_smul_left,show ⟪v,(e:Velocity)⟫_ℝ = _ from hv,mul_zero]
  have he (σ : Direction) : projected v σ = ‖v‖*dot d σ := by
    change _ = ‖v‖ * ⟪‖v‖⁻¹ • v,(σ:Velocity)⟫_ℝ
    rw [real_inner_smul_left,mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr h)]
    rfl
  simp only [he,mul_pow,integral_const_mul,angle_perpendicular hb hd]

end FengWangKac.Boltzmann
