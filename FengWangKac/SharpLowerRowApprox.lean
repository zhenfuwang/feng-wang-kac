import FengWangKac.SharpLowerRowLimit
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

/-! # Uniform approximation of the initial row by smooth compact tests -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace FengWangKac.Sharp.Lower

variable {n k : ℕ} {F G X Y : Configuration n → ℝ} {a B C D M : ℝ}
open Rosenthal Ghost
variable {r : ℕ} {p l L : ℝ} {f : Velocity → ℝ}
open DualFlux
variable {A : Velocity →L[ℝ] Velocity}
variable {d c : ℝ} {P : ℝ → Configuration n → ℝ} {t T : ℝ} {u : ℝ → Velocity → ℝ}
variable {U H : ℝ}
variable {Y₂ Z₂ : Configuration 2 → ℝ} {K : Velocity × Velocity → ℝ}
  {i j : Fin n} {J : ℝ}
variable {b : InitialBounds} {σ : ℝ → Velocity → DiffusionFrame}
open First
variable {H₁ H₂ : Velocity × Velocity → ℝ}
variable {φ ψ : Velocity → ℝ}

theorem compact_approx (hc : Continuous φ) (hk : HasCompactSupport φ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : Velocity → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ ∀ v, |φ v - ψ v| ≤ ε := by
  obtain ⟨g,hg,he⟩ := (hk.uniformContinuous_of_continuous hc).exists_contDiff_dist_le hε
  have hb : Continuous bracket := by unfold bracket; fun_prop
  obtain ⟨B,hB⟩ := (show IsCompact (tsupport φ) from hk).exists_bound_of_continuousOn hb.continuousOn
  obtain ⟨m,hm⟩ := exists_nat_gt B
  refine ⟨fun v => cutoff m v * g v,(cutoff_smooth m).mul hg,(cutoff_compact m).mul_right,
    fun v => ?_⟩
  have ht : cutoff m v * φ v = φ v := by
    by_cases hv : φ v = 0
    · simp [hv]
    have hu := (le_abs_self _).trans (hB v (subset_tsupport φ hv))
    rw [show cutoff m v = 1 from fluxCutoff_one (by linarith),one_mul]
  calc
    _ = |cutoff m v * (φ v - g v)| := by rw [mul_sub,ht]
    _ ≤ |φ v - g v| := by
      rw [abs_mul,abs_of_nonneg (show 0 ≤ cutoff m v from fluxCutoff_nonneg _ _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (fluxCutoff_le_one _ _)
    _ ≤ ε := by simpa only [Real.dist_eq,abs_sub_comm (g v)] using (he v).le

theorem row_continuous (μ : Measure Velocity) [IsProbabilityMeasure μ] (hk : Test K)
    (hc : Continuous K) : Continuous (rowMean μ K) := by
  obtain ⟨B,hB⟩ := hk.bound
  refine continuous_iff_continuousAt.mpr fun v => ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B)
    (Eventually.of_forall fun x => (row hk x).meas.aestronglyMeasurable) ?_
    (integrable_const _) ?_
  · exact Eventually.of_forall fun x => ae_of_all _ fun y => by
      simpa only [Real.norm_eq_abs] using hB (x,y)
  · exact ae_of_all _ fun y => (hc.comp (continuous_id.prodMk (continuous_const (y := y)))).tendsto v

theorem row_compact (μ : Measure Velocity) (hc : HasCompactSupport K) :
    HasCompactSupport (rowMean μ K) := by
  refine HasCompactSupport.of_support_subset_isCompact
    ((show IsCompact (tsupport K) from hc).image continuous_fst) ?_
  intro x hx
  by_contra h
  have he (y) : K (x,y) = 0 := by
    by_contra hy
    exact h ⟨(x,y),subset_tsupport K hy,rfl⟩
  exact hx (by simp [rowMean,he])

end FengWangKac.Sharp.Lower
