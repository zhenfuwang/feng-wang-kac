import FengWangKac.BoltzmannMomentForm

/-! # Angular action on the moment form of any input law with finite second moment -/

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

theorem split_inner_bound (v ξ : Velocity) (σ : Direction) :
    |splitDiff (fun z => ⟪v,z⟫_ℝ^2) ξ σ| ≤ ‖v‖^2*‖ξ‖^2 := by
  have h₁ := inner_squared_le v (splitFreq ξ σ).1
  have h₂ := inner_squared_le v (splitFreq ξ σ).2
  have he := congrArg (‖v‖^2 * ·) (split_energy ξ σ)
  unfold splitDiff
  apply abs_le.mpr
  constructor
  · linarith only [inner_squared_le v ξ,sq_nonneg ⟪v,(splitFreq ξ σ).1⟫_ℝ,
      sq_nonneg ⟪v,(splitFreq ξ σ).2⟫_ℝ]
  linarith only [h₁,h₂,he,sq_nonneg ⟪v,ξ⟫_ℝ]

namespace HasEnergy

theorem split_integral (h : HasEnergy μ) (ξ : Velocity) (σ : Direction) :
    splitDiff (secondForm μ) ξ σ = ∫ v, splitDiff (fun z => ⟪v,z⟫_ℝ^2) ξ σ ∂μ := by
  simp only [splitDiff,secondForm]
  rw [← integral_add (h.inner_squared _) (h.inner_squared _)]
  exact (integral_sub ((h.inner_squared _).add (h.inner_squared _)) (h.inner_squared _)).symm

theorem split_average [SFinite μ] (h : HasEnergy μ) (hb : b.Cutoff) (ξ : Velocity) :
    (∫ σ, splitDiff (secondForm μ) ξ σ ∂angleLaw b (freqAxis ξ)) =
      3*b.variance/4 * (temperature μ*‖ξ‖^2 - secondForm μ ξ) := by
  let e := freqAxis ξ
  haveI := angleLaw_prob hb e
  let G := fun (v : Velocity) (σ : Direction) => splitDiff (fun z => ⟪v,z⟫_ℝ^2) ξ σ
  have hi : Integrable (Function.uncurry G) (μ.prod (angleLaw b e)) := by
    have hg : Continuous (Function.uncurry G) := by
      have hs := split_continuous ξ
      unfold G Function.uncurry splitDiff
      fun_prop
    refine ((h.integrable.mul_const (‖ξ‖^2)).comp_fst (angleLaw b e)).mono'
      hg.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs]
    exact split_inner_bound _ _ _
  simp_rw [h.split_integral]
  refine (integral_integral_swap hi).symm.trans ?_
  simp only [G,e,split_squared_average hb,integral_const_mul]
  rw [integral_sub ((h.integrable.div_const 3).mul_const _) (h.inner_squared ξ),
    integral_mul_const,integral_div]
  rfl

theorem split_eq (h : HasEnergy μ) (ξ : Velocity) (σ : Direction) :
    splitDiff (secondForm μ) ξ σ =
      ‖ξ‖^2/2 * (secondForm μ σ - secondForm μ (freqAxis ξ)) := by
  rw [h.split_integral]
  simp only [split_inner_squared]
  have he (v : Velocity) : ‖ξ‖^2/2 * projected v σ^2 - ⟪v,ξ⟫_ℝ^2/2 =
      ‖ξ‖^2/2 * (projected v σ^2 - projected v (freqAxis ξ)^2) := by
    rw [← axis_projected v ξ]
    ring
  simp_rw [he]
  unfold projected
  rw [integral_const_mul,integral_sub (h.inner_squared _) (h.inner_squared _)]
  rfl

end HasEnergy

end FengWangKac.Boltzmann
