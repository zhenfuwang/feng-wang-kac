import FengWangKac.SharpCommonDatum

/-!
# Uniform bounds for all logarithmic derivatives of the reference

The first two derivatives have no scale loss. Each subsequent
derivative costs at most one inverse power of the smoothing scale.
-/

noncomputable section
open Real
open scoped ContDiff
namespace FengWangKac.Sharp.Common.Datum
open HigherBernstein

variable {G H : ℝ}

theorem density_growth (G H : ℝ) (I : Word) (hi : 0 < I.length) :
    Growth (fun x : Datum G H × Velocity => x.1.h) (fun x => bracket x.2)
      (I.length - 2) (normalized (fun x => x.1.ref) Prod.snd I) := by
  induction I using List.reverseRecOn with
  | nil => simp at hi
  | append_singleton I i _ =>
    by_cases hI : I = []
    · subst I
      apply growth_of_le (fun _ => bracket_ge_one _) (2*G) 1
      rintro ⟨d,v⟩
      have hg := d.flux.gradient_nonneg
      have hw : bracket v ≤ exp (bracket v) := by linarith only [add_one_le_exp (bracket v)]
      simpa [normalized] using (d.first_le i v).trans (mul_le_mul_of_nonneg_left hw (by positivity))
    exact growth_of_le (fun _ => bracket_ge_one _) (kernelNorm I * (4 * (H+G^2))) (2 + 4*G)
      (fun x => x.1.higher_le I hI i x.2)

theorem log_growth (G H : ℝ) (I : Word) (hi : 0 < I.length) :
    ∃ A > (0:ℝ), ∀ d : Datum G H, ∀ v, d.h ^ (I.length-2) *
      |partialD I (logDensity d.ref) v| ≤ exp (A * bracket v) := by
  have hu := growth_calculus (h := fun x : Datum G H × Velocity => x.1.h)
    (b := fun x => bracket x.2) (fun x => x.1.small) (fun x => x.1.large)
    (fun _ => bracket_ge_one _)
  obtain ⟨A,hA,ha⟩ := hu.to_log 2 (f := fun x => x.1.ref) (z := Prod.snd)
    (fun x => x.1.positive) (fun x => x.1.smooth) (density_growth G H) I hi
  exact ⟨A,hA,fun d v => ha (d,v)⟩

theorem score_le (d : Datum G H) (i : Fin 3) (v : Velocity) :
    |partialD [i] (logDensity d.ref) v| ≤ 2*G*bracket v := by
  have hs : ContDiff ℝ ∞ (logDensity d.ref) := d.smooth.log fun v => (d.positive v).ne'
  have h := d.first_le i v
  rw [Ordered.density_first d.positive (hs.differentiable (by simp)) i,
    mul_div_cancel_left₀ _ (d.positive v).ne'] at h
  exact h

end FengWangKac.Sharp.Common.Datum
