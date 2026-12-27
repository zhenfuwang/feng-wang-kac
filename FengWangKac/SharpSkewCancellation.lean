import FengWangKac.SharpSkewParticle
import FengWangKac.SharpDualSecondary
import FengWangKac.SharpDualTertiary

/-! # Cancellation of the radial term in the full ordered-pair average -/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Skew
open DualFlux

variable {N : ℕ} {f g ψ : Velocity → ℝ} {φ : Velocity → Velocity}
  {P R : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {G H l L : ℝ} {μ : Measure Velocity}

variable {p M D : ℝ} {r : ℕ}

theorem total_three (U V W : Fin N → Fin N → ℝ) :
    totalPairs (fun i j => U i j + (V i j + W i j)) =
      totalPairs U + totalPairs W + totalPairs V := by
  simp only [totalPairs,sum_add_distrib,add_div]
  ring

theorem cancel_transport (h : Frame l L G H p M r f P R A) (t : Observable P f g φ D)
    (hs : ContDiff ℝ 1 f) (hψ : ContDiff ℝ ∞ ψ) (he : gradient ψ = φ)
    (ht : Integrable (fun v => ‖φ v‖^4) (h.profile.toPositiveDensity.law : Measure Velocity))
    (V : Configuration N) :
    let μ := (h.profile.toPositiveDensity.law : Measure Velocity)
    totalPairs (scalarRows μ (transport f φ) V) =
      totalPairs (scalarRows μ (remainder f φ) V) +
      totalPairs (twistPairs μ φ (shiftScore f A) V) +
      totalPairs (correction (meanVelocity μ) φ A V) := by
  intro μ
  haveI : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (h.profile.toPositiveDensity.law : Measure Velocity))
  have h₁ := (bracket_power h.lower h.upper h.profile (by decide : 0 < 1)).1
  have h₂ := (bracket_power h.lower h.upper h.profile (by decide : 0 < 2)).1
  have h₈ := (bracket_power h.lower h.upper h.profile (by decide : 0 < 8)).1
  simp only [pow_one] at h₁
  have hi : Integrable (fun w => w) μ :=
    h₁.mono' measurable_id.aestronglyMeasurable (ae_of_all _ fun w => norm_le_bracket w)
  have hz := reference_zero h.profile.toPositiveDensity hs h.flux hψ he h₂ ht
  rw [← total_three]
  refine congrArg totalPairs (funext fun i => funext fun j => ?_)
  exact (center_split hi h₈ h.flux t.cont (t.budget h).1 hz (V i) (V j)).trans
    (congrArg (_ + ·) (shift_contraction hi f φ A V i j))

theorem combine_zero {X Y Z T : Configuration N → ℝ} {B C : ℝ}
    (hx : IntegralBound P X B) (hy : IntegralBound P Y C)
    (hz : Integrable (fun V => Z V * P V) ∧ (∫ V, Z V * P V) = 0)
    (he : ∀ V, T V = X V + Y V + Z V) : IntegralBound P T (B+C) := by
  constructor
  · simp_rw [he,add_mul]
    exact (hx.int.add'' hy.int).add'' hz.1
  simp_rw [he,add_mul]
  rw [integral_add (hx.int.add'' hy.int) hz.1,hz.2,add_zero,integral_add hx.int hy.int]
  exact (abs_add_le _ _).trans (add_le_add hx.bound hy.bound)

theorem centered_bound (h : Frame l L G H p M r f P R A) (t : Observable P f g φ D)
    (hs : ContDiff ℝ 1 f) (hψ : ContDiff ℝ ∞ ψ) (he : gradient ψ = φ)
    (ht : Integrable (fun v => ‖φ v‖^4) (h.profile.toPositiveDensity.law : Measure Velocity))
    (hx : Integrable (fun v => bracket v^8 * g v))
    (hy : Integrable (fun v => ‖φ v‖^8 * g v)) :
    let μ := (h.profile.toPositiveDensity.law : Measure Velocity)
    IntegralBound P (fun V => totalPairs (scalarRows μ (transport f φ) V))
      (4 * √(M * scalarCost l L G H r) * √D +
        4 * (tertiaryCost l L G H M r * (1+√(First.loss P f (shiftScore f A) p)) * √D)) := by
  intro μ
  have hz := total_zero (T := correction (meanVelocity μ) φ A)
    fun _ _ hij => particle_zero h t hψ he hx (meanVelocity μ) hij
  exact combine_zero (h.secondary_rate t) (h.tertiary_rate t hx hy) hz
    (cancel_transport h t hs hψ he ht)

end FengWangKac.Sharp.Skew
