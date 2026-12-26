import FengWangKac.ShortTailMarginalBasic
import FengWangKac.ShortHeatBasic
import FengWangKac.LargeNumbersPivot

/-!
# One-particle input to heat regularization

Projecting onto an arbitrary particle keeps the full small factor
exp(−2N). After division by this factor and the reference prefactor,
the marginal is admissible for heat flow estimates.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.ShortTail

variable {N : ℕ} {L : ℝ} {G : Configuration N → ℝ}

theorem Dominated.marginal_one (h : Dominated L G) (hL : 0 < L)
    (hi : Integrable G) (i : Fin N) :
    ∃ g : Velocity → ℝ, Marginal G (fun V => V i) g ∧
      ∀ᵐ x ∂volume, g x ≤ exp (-2 * (N:ℝ)) * reference L x := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e : Velocity × Configuration n ≃ᵐ Configuration (n+1) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ => Velocity) i).symm
    have he : MeasurePreserving e := (volume_preserving_piFinSuccAbove (fun _ => Velocity) i).symm
    refine marginal_of_split hL hi (h.mono fun _ hv => hv.1) (fun V => V i)
      (fun x => exp (-2 * ((n+1:ℕ):ℝ)) * reference L x) e he
      (fun p => insertVelocity_same i p.1 p.2) ?_
    filter_upwards [he.quasiMeasurePreserving.ae (h.plain hL)] with p hp
    change G (e p) ≤ exp (-2 * ((n+1:ℕ):ℝ)) *
      tensorDensity (reference L) (insertVelocity i p.1 p.2) at hp
    rwa [tensorDensity_insertVelocity,← mul_assoc] at hp

theorem marginal (hL : 0 < L) :
    ∃ A > (0:ℝ), ∃ α > (0:ℝ), ∀ {N : ℕ} {G : Configuration N → ℝ},
      Dominated L G → Integrable G → 0 < (∫ V, G V) → ∀ i : Fin N,
      ∃ g : Velocity → ℝ, Marginal G (fun V => V i) g ∧
        ShortHeat.Admissible α (fun x => g x / (exp (-2 * (N:ℝ)) * A)) := by
  let A := L * exp (2 * energyTilt L) / gaussianMomentBound L
  have hA : 0 < A := div_pos (mul_pos hL (exp_pos _)) (moment_pos hL)
  refine ⟨A,hA,2 * energyTilt L,mul_pos zero_lt_two (tilt_pos hL),?_⟩
  intro N G h hi hm i
  obtain ⟨g,hg,hb⟩ := h.marginal_one hL hi i
  refine ⟨g,hg,hg.measurable.div_const _,?_,?_⟩
  · filter_upwards [hg.nonneg,hb] with x hx hb'
    refine ⟨div_nonneg hx (by positivity),(div_le_iff₀' (by positivity)).mpr ?_⟩
    rw [mul_assoc]
    exact hb'
  · rw [integral_div,hg.mass]
    positivity

end FengWangKac.ShortTail
