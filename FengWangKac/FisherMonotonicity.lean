import FengWangKac.RotationJointCutoff
import FengWangKac.FisherAntitone
import FengWangKac.FisherSign
import FengWangKac.LocalLandauCentering

/-!
# Monotonicity of Fisher information for the Coulomb Landau equation

The angular estimate applies to the centered tensor square. Its
cutoff error is bounded by the finite entropy dissipation times the
square of the cutoff scale. Removing the cutoff proves the sign of
the pair integral. The derivative identity and continuity at the
initial time then give the bound on the whole half-line.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac

open Rotation

theorem fisherPair_nonpos {f : Velocity → ℝ} (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (hi : Integrable (fisherPair f)) (hd : Integrable (landauDissipationDensity f)) :
    (∫ p, fisherPair f p) ≤ 0 := by
  obtain ⟨C,_,hc⟩ := MomentGrowth.cutoff_gradient
  refine fisherPair_nonpos_of_cutoff hf hp hi
    (B := 240 * C^2 * (∫ c, ∫ r, centeredLoss f c r)) ?_
  intro s hs
  have h := joint_cutoff hs (hc s hs) (centeredProduct_joint hf)
    (centeredProduct_pos hp) (centeredProduct_even f) (centeredLoss_integrable hf hp hd)
  refine h.trans_eq ?_
  change 240 * (C*s)^2 * (∫ c, ∫ r, centeredLoss f c r) = _
  ring

namespace LocalLandauInputs

variable {a : InitialBounds} {u : ℝ → Velocity → ℝ}

theorem nonpos_pair (h : LocalLandauInputs a u) (t : ℝ) (ht : 0 < t) :
    (∫ p, fisherPair (u t) p) ≤ 0 :=
  fisherPair_nonpos (Bernstein.smooth_space h.smooth ht) (h.pos t ht.le)
    (h.fisher_pair_derivative t ht).1 (h.dissipation_integrable ht)

theorem fisher_antitone (h : LocalLandauInputs a u) :
    AntitoneOn (fun t => ∫ v, ‖logGradient (u t) v‖ ^ 2 * u t v) (Ici 0) :=
  h.fisher_antitone_of_pair h.nonpos_pair

theorem fisher_le_initial (h : LocalLandauInputs a u) (t : ℝ) (ht : 0 ≤ t) :
    (∫ v, ‖logGradient (u t) v‖ ^ 2 * u t v) ≤ a.I₀ :=
  h.fisher_le_of_pair h.nonpos_pair t ht

end LocalLandauInputs

end FengWangKac
