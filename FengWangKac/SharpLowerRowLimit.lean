import FengWangKac.SharpLowerDecompose

/-! # Continuity at zero of the reference measure and the rows of bounded kernels -/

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

instance origin_countable (u : ℝ → Velocity → ℝ) : (origin u).IsCountablyGenerated := by
  unfold origin
  infer_instance

theorem ref_limit (h : Control l L D p M J u) (v : Velocity) :
    Tendsto (fun s : Sample u => s.ref v) (origin u) (𝓝 (u 0 v)) := by
  have hc : ContinuousOn (fun t => u t v) (Ici 0) :=
    h.continuity.comp (continuous_id.prodMk (continuous_const (y := v))).continuousOn
      fun t ht => ⟨ht,mem_univ _⟩
  exact (hc 0 (mem_Ici.mpr le_rfl)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨time_limit u,Eventually.of_forall fun s => s.time.1⟩)

theorem Control.l1 (h : Control l L D p M J u) (hf : PositiveDensity (u 0)) :
    Tendsto (fun s : Sample u => velocityL1 s.ref (u 0)) (origin u) (𝓝 0) := by
  have ht : Tendsto (fun s : Sample u => ∫ v, |s.ref v - u 0 v|) (origin u)
      (𝓝 (∫ _ : Velocity, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun v => L * exp (-l * ‖v‖^2) + u 0 v)
      (Eventually.of_forall fun s =>
        ((h.bounds s).profile.integrable.sub' hf.integrable).abs.aestronglyMeasurable)
      (Eventually.of_forall fun s => ?_)
      (((gaussian_integrable_velocity h.window.lower).const_mul _).add hf.integrable) ?_
    · filter_upwards [(h.bounds s).profile.upper] with v hv
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_pos ((h.bounds s).profile.pos v),abs_of_pos (hf.pos v)]
      exact add_le_add hv le_rfl
    filter_upwards with v
    simpa using ((ref_limit h v).sub_const (u 0 v)).abs
  rwa [integral_zero] at ht

theorem row_bound {g : Velocity → ℝ} (hf : PositiveDensity f) (hg : PositiveDensity g)
    (hk : Test K) (hb : ∀ z, |K z| ≤ B) (v : Velocity) :
    |rowMean (hf.law : Measure Velocity) K v - rowMean (hg.law : Measure Velocity) K v| ≤
      B * velocityL1 f g := by
  have hi := (row hk v).integrable_mul hf.integrable
  have hj := (row hk v).integrable_mul hg.integrable
  rw [rowMean,rowMean,hf.integral_law,hg.integral_law]
  simp_rw [mul_comm (K _)]
  rw [← integral_sub hi hj,velocityL1,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (integral_mono (hi.sub' hj).abs ((hf.integrable.sub' hg.integrable).abs.const_mul _) ?_)
  intro w
  dsimp only
  rw [← sub_mul,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _)

theorem Control.row_difference (h : Control l L D p M J u) (hf : PositiveDensity (u 0))
    (hk : Test K) (hb : ∀ z, |K z| ≤ B) (s : Sample u) (v : Velocity) :
    |rowMean (h.measure s : Measure Velocity) K v - rowMean (hf.law : Measure Velocity) K v| ≤
      B * velocityL1 s.ref (u 0) := row_bound (h.bounds s).profile.toPositiveDensity hf hk hb v

end FengWangKac.Sharp.Lower
