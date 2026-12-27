import FengWangKac.SharpLowerIncrement

/-! # First closing the equation on smooth rows, then on all the singular kernels -/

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
variable {v w : Velocity}

theorem Control.increment_size (h : Control l L D p M J u) (hi : InitialDensity b (u 0))
    (ha : Admissible φ) :
    ∃ B, ∀ t ∈ Icc (0:ℝ) 1, |mean (u t) φ - mean (u 0) φ| ≤ B*t := by
  obtain ⟨_,_,hk⟩ := ha.kernel
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (h.source_continuous hi hk.test)
  refine ⟨B,fun t ht => ?_⟩
  rw [h.continuum hi ha ht,increment]
  exact integral_bound ht.1 fun r hr => by
    simpa only [Real.norm_eq_abs] using hB r ⟨hr.1.le,hr.2.trans ht.2⟩

theorem Control.smooth_rows (h : Control l L D p M J u) (hi : InitialDensity b (u 0)) :
    SmoothRows u := by
  intro φ hc hk
  have ha := admissible_compact hc hk
  obtain ⟨B,hb⟩ := h.increment_size hi ha
  obtain ⟨_,_,hK⟩ := ha.kernel
  obtain ⟨E,_,he⟩ := h.error_bound hK.test
  have ht := (time_limit u).const_mul (E+B)
  rw [mul_zero] at ht
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with s hs
  let i : Fin s.n := ⟨0,s.pos⟩
  have hd := h.bounds s
  have hv := hd.one_value ha s.pos i (h.finite s)
    (finite_product h.window.lower h.window.upper zero_lt_one hd.profile hd.cont)
  have hg := h.first_correction hi s ha i (B := E) (fun _ _ => he _)
  rw [Real.dist_eq,sub_zero,Sample.rowError,hv,abs_mul,abs_of_nonneg (sub_nonneg.mpr s.cast_one)]
  refine lt_of_le_of_lt ((mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one)
    (abs_nonneg _)).trans ?_) hs
  rw [← abs_of_pos s.cast_pos,← abs_mul]
  have hu : |mean s.ref φ - mean (u 0) φ| ≤ B*s.t := hb s.t s.time
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hg,abs_le.mp hu]

theorem Control.kernel_limit (h : Control l L D p M J u) (hi : InitialDensity b (u 0))
    (ha : Admissible φ) :
    Tendsto (fun s => s.error (weakKernel φ)) (origin u) (𝓝 0) := by
  obtain ⟨_,_,hk⟩ := ha.kernel
  have hf := (h.profiles hi 0 ⟨le_rfl,zero_le_one⟩).1.toPositiveDensity
  exact h.source hf (h.smooth_rows hi) hk

/-- Uniform little-o of the integrated source on a time interval independent of n. -/
theorem Control.short_time (h : Control l L D p M J u) (hi : InitialDensity b (u 0))
    (ha : Admissible φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∃ δ > (0:ℝ), ∀ s : Sample u, m ≤ s.n → s.t ≤ δ → ∀ i : Fin s.n,
      |(s.n:ℝ) * (labelValue s.density φ i - mean s.ref φ) +
        (mean s.ref φ - mean (u 0) φ)| ≤ ε*s.t := by
  have he : ∀ᶠ s in origin u, |s.error (weakKernel φ)| ≤ ε :=
    ((h.kernel_limit hi ha).abs.eventually (ge_mem_nhds (by simpa using hε : |(0:ℝ)| < ε)))
  obtain ⟨m,δ,hδ,hb⟩ := uniform_interval he
  exact ⟨m,δ,hδ,fun s hn ht i => h.first_correction hi s ha i
    (fun r hr => hb (s.earlier r hr) hn (hr.2.trans ht))⟩

end FengWangKac.Sharp.Lower
