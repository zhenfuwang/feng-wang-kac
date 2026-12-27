import FengWangKac.BoltzmannGridLimit

/-! # Identification of coordinate derivatives by uniform Taylor remainders -/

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

private theorem scalar_limit (U : Ultrafilter ℕ) (u : ℕ → ℝ) (hu : ∀ n, |u n| ≤ L) :
    ∃ y : ℝ, Tendsto u U (𝓝 y) := by
  have hb : (↑(U.map u) : Filter ℝ) ≤ 𝓟 (Icc (-L) L) := by
    rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
    exact Eventually.of_forall fun n => abs_le.mp (hu n)
  obtain ⟨x,_,ht⟩ := isCompact_Icc.ultrafilter_le_nhds _ hb
  rw [Ultrafilter.coe_map] at ht
  exact ⟨x,ht⟩

variable {u : ℕ → Velocity → ℝ} {U : Ultrafilter ℕ}

theorem Cubic.limit_derivative (hc : ∀ n, Cubic (u n) m L) (hi : I.length ≤ 1)
    (hu : ∀ v, Tendsto (fun n => partialD I (u n) v) U (𝓝 (h v))) :
    Differentiable ℝ h ∧ ∀ i v,
      Tendsto (fun n => partialD (i::I) (u n) v) U (𝓝 (D (basis i) h v)) := by
  have hd (v : Velocity) : DifferentiableAt ℝ h v ∧ ∀ i,
      Tendsto (fun n => partialD (i::I) (u n) v) U (𝓝 (D (basis i) h v)) := by
    choose q hq using fun i : Fin 3 =>
      scalar_limit U (fun n => partialD (i::I) (u n) v)
        (fun n => (hc n).bound _ (by simp; omega) _)
    have hr (z : Velocity) :
        |h (v+z) - h v - Sharp.Common.linear q z| ≤ 9*L*‖z‖^2 := by
      have ht : Tendsto (fun n => fderiv ℝ (partialD I (u n)) v z) U
          (𝓝 (Sharp.Common.linear q z)) := by
        rw [Sharp.Common.linear_apply]
        refine Tendsto.congr' (Eventually.of_forall fun n => ?_)
          (tendsto_finset_sum _ fun i _ => (hq i).const_mul (z i))
        exact (Sharp.Common.expansion (fderiv ℝ (partialD I (u n)) v) z).symm
      exact le_of_tendsto (((hu (v+z)).sub (hu v)).sub ht).abs
        (Eventually.of_forall fun n => ((hc n).test hi).remainder v z)
    have he : HasFDerivAt h (Sharp.Common.linear q) v := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
      intro ε hε
      have h₁ : ∀ᶠ w : Velocity in 𝓝 0, 9*L*‖w‖ < ε :=
        ((continuous_const.mul continuous_norm).tendsto (0 : Velocity)).eventually
          (gt_mem_nhds (by simpa using hε))
      filter_upwards [h₁] with z hz
      rw [Real.norm_eq_abs]
      refine (hr z).trans ?_
      rw [sq,← mul_assoc]
      exact mul_le_mul_of_nonneg_right hz.le (norm_nonneg _)
    refine ⟨he.differentiableAt,fun i => ?_⟩
    change Tendsto _ _ (𝓝 (fderiv ℝ h v (basis i)))
    rw [he.fderiv,Sharp.Common.linear_basis]
    exact hq i
  exact ⟨fun v => (hd v).1,fun i v => (hd v).2 i⟩

end FengWangKac.Boltzmann
