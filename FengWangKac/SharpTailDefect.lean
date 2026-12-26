import FengWangKac.SharpTailTransfer
import FengWangKac.SharpPowerRate

/-!
# The power defect on the localized tilt

The radial correction to the score drops out of the mixed collision
form. Weak integration by parts then identifies the mean defect on
this branch with the normalized flux pairing times the particle count.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace ContDiff

namespace FengWangKac.Sharp

variable {N : ℕ} {F : Configuration N → ℝ} {l L K p : ℝ}
  {A : Configuration N → Configuration N} {f : Velocity → ℝ} {U H : ℝ}

def meanRate (f : Velocity → ℝ) (V : Configuration N) :=
  ∑ i, meanDefect f (V i)

theorem cutoffScore_mixed (f : Velocity → ℝ) (A : Configuration N → Configuration N)
    (K p : ℝ) (V Y : Configuration N) :
    KacEntropyYoung.mixed V (cutoffScore f A K p V) Y =
      KacEntropyYoung.mixed V (p • shiftScore f A V) Y := by
  let ψ := tiltWeight K N
  have hψ : Differentiable ℝ ψ := (tiltWeight_smooth K N).differentiable (by simp)
  let d := (ψ (energy V))⁻¹ * (2 * deriv ψ (energy V))
  let X := p • shiftScore f A V
  have he : cutoffScore f A K p V = fun i => X i + d • V i := by
    funext i
    change X i + (ψ (energy V))⁻¹ • particleGradient (ψ ∘ energy) i V = _
    rw [particleGradient_comp_energy hψ,smul_smul]
  simp only [KacEntropyYoung.mixed,he,
    show ∀ i j, X i + d • V i - (X j + d • V j) = X i - X j + d • (V i - V j)
      from fun _ _ => by module,inner_add_left,real_inner_smul_left,coulomb_orthogonal,
    mul_zero,add_zero]
  rfl

theorem cutoff_powerDefect (hn : 0 < N) (f : Velocity → ℝ)
    (A : Configuration N → Configuration N) (F : Configuration N → ℝ) (K p : ℝ)
    (V : Configuration N) :
    powerDefect (shiftScore f A) (productScore f) (meanRate f) p V * F V =
      N * (meanFieldDefect f V * F V - remainderDensity f F (cutoffScore f A K p) V) := by
  have hn' : (N : ℝ) ≠ 0 := by positivity
  rw [powerDefect,← cutoffScore_mixed f A K]
  simp only [KacEntropyYoung.mixed,productScore,meanRate,meanFieldDefect,remainderDensity,
    pairRemainder,collisionFlux,sum_add_distrib]
  field_simp
  ring

theorem cutoff_powerDefect_integral (hn : 0 < N) (hf : GaussianProfile l L f)
    (hl : 0 < l) (hL : 0 < L) (hc : ContDiff ℝ (1+1) f) (hb : FluxBounds f U H)
    (hF : EntropyPair F (tensorDensity f)) (hs : Function.support F ⊆ lowEnergy (2*K) N)
    (hp : HasWeakRelativeScore F f (cutoffScore f A K p)) :
    (∫ V, powerDefect (shiftScore f A) (productScore f) (meanRate f) p V * F V) =
      N * integratedFluxDefect F (cutoffScore f A K p) (collisionFlux f) (meanFlux f) := by
  have hd (i j : Fin N) (hij : i ≠ j) :=
    hp.integrable_directed hF.integrable_left hF.nonneg hs hb hij
  have hg := contDiff_logGradient hf.pos hc
  have he := hp.integratedDefect_eq hF.integrable_left hs hg hb (hf.meanFlux_regular hl hL hc hb) hd
  obtain ⟨hr,hz⟩ := hp.remainder_zero hs hg hb hd
  have hi := (hp.absolute_iff_relative hf hl hL hc hb hF.integrable_left hF.nonneg hs).1
  simp_rw [cutoff_powerDefect hn f A F K p]
  rw [integral_const_mul,integral_sub hi hr,hz,sub_zero,← he]
  rfl

end FengWangKac.Sharp
