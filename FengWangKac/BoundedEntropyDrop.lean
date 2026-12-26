import FengWangKac.KacEnvelopeDrop
import FengWangKac.BoundedEntropyCoreBranch

/-!
# Entropy drop for the solution selected by uniqueness at the initial datum

Comparison with the bounded solution gives the Gaussian envelopes.
The entropy estimate itself uses only those envelopes and finite energy.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology

namespace FengWangKac

open SmoothParticle IteratedIntegral

variable {N : ℕ} {F : ℝ → Configuration N → ℝ} {ψ : ℝ → ℝ}
  {a : InitialBounds} {f : Velocity → ℝ} {r t : ℝ}

/-- Propagate an arbitrary tested lower bound through both limits. -/
theorem UniqueWeakKacFrom.entropy_drop (hw : UniqueWeakKacFrom F) (hn : 0 < N)
    (hF : IsWeakKacSolution F) (hf : InitialDensity a f) (hi : F 0 = tensorDensity f)
    (hcψ : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ) (hb : ∀ x, 0 ≤ x → ψ x ∈ Icc 0 1)
    (hr : 0 ≤ r) (hrt : r ≤ t) {g : ℝ → ℝ} (hg : IntervalIntegrable g volume r t)
    (htest : ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), Tested (cost F ψ) (error N ψ) s (g s)) :
    (∫ s in r..t, g s) ≤ weightedEntropy ψ (F r) - weightedEntropy ψ (F t) := by
  have he : KacEnvelope F := hw.gaussian hf hi
  exact he.entropy_drop hn hF (hF.integrable_energy_of_gaussian hi hf.pos hf.mass
    (ae_of_all _ hf.gaussian) le_rfl) hcψ hk hb hr hrt hg htest

/-- Contraction requires no global Fisher information or weak score. -/
theorem UniqueWeakKacFrom.entropy_contraction (hw : UniqueWeakKacFrom F) (hn : 0 < N)
    (hF : IsWeakKacSolution F) (hf : InitialDensity a f) (hi : F 0 = tensorDensity f) :
    CompactEntropyContraction F := by
  have he : KacEnvelope F := hw.gaussian hf hi
  exact he.entropy_contraction hn hF (hF.integrable_energy_of_gaussian hi hf.pos hf.mass
    (ae_of_all _ hf.gaussian) le_rfl)

end FengWangKac
