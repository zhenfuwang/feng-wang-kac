import FengWangKac.BoltzmannProfileLimit

/-! # Time integration of the full collision operator on the limiting profile -/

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
variable {ρ : Measure ℝ} {δ : ℝ}

namespace LocalData.ApproxLimit

variable {D : LocalData b γ a f} (U : D.ApproxLimit)

theorem profile_equation (ht : t ∈ Icc 0 D.T) (v : Velocity) :
    IntervalIntegrable (fun s => profileCollision b γ a (U.H s) v) volume 0 t ∧
      U.H t v = f v + ∫ s in (0:ℝ)..t, profileCollision b γ a (U.H s) v := by
  let μ := volume.restrict (Ioc (0:ℝ) t)
  have hl : ∀ᵐ s ∂μ, Tendsto (fun n => D.rhs (U.ε n) v s) atTop
      (𝓝 (profileCollision b γ a (U.H s) v)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact U.rhs_limit ⟨hs.1.le,hs.2.trans ht.2⟩ v
  have hm (n) : AEStronglyMeasurable (D.rhs (U.ε n) v) μ :=
    (D.rhs_measurable _ v).aestronglyMeasurable
  have hb (n) : ∀ᵐ s ∂μ, ‖D.rhs (U.ε n) v s‖ ≤ D.speedBound := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs]
    exact D.rhs_bound (U.range n) v ⟨hs.1.le,hs.2.trans ht.2⟩
  have hi : Integrable (fun _ => D.speedBound) μ := integrable_const _
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
  refine ⟨hi.mono' (aestronglyMeasurable_of_tendsto_ae _ hm hl) ?_,?_⟩
  · filter_upwards [hl,ae_all_iff.2 hb] with s hs h
    exact le_of_tendsto hs.norm (Eventually.of_forall h)
  have he : Tendsto (fun n => ∫ s in (0:ℝ)..t, D.rhs (U.ε n) v s) atTop
      (𝓝 (∫ s in (0:ℝ)..t, profileCollision b γ a (U.H s) v)) := by
    simp only [intervalIntegral.integral_of_le ht.1]
    exact tendsto_integral_of_dominated_convergence _ hm hi hb hl
  have hx := le_of_tendsto_of_tendsto
    ((U.pointwise t ht v).sub (he.const_add (f v))).abs (U.zero.const_mul D.speedBound)
    (Eventually.of_forall fun n => D.path_error (U.range n) v ht)
  rw [mul_zero,abs_nonpos_iff,sub_eq_zero] at hx
  exact hx

theorem time_bound (hs : s ∈ Icc 0 D.T) (ht : t ∈ Icc 0 D.T) (v : Velocity) :
    |U.H t v - U.H s v| ≤ |t-s| * D.speedBound := by
  have he := le_of_tendsto_of_tendsto
    ((U.pointwise t ht v).sub (U.pointwise s hs v)).abs
    ((U.zero.const_add |t-s|).mul_const D.speedBound)
    (Eventually.of_forall fun n => D.path_temporal (U.range n) v hs ht)
  rwa [add_zero] at he

end LocalData.ApproxLimit

end FengWangKac.Boltzmann
