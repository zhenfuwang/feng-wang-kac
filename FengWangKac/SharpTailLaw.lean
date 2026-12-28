import FengWangKac.SharpTailGlobal
import FengWangKac.SharpPowerLaw

/-!
# Power balance for the original and smoothed products

Uniform control of the product collision form on compact sets follows
from the bounds on the two logarithmic derivatives. The weak particle
law then satisfies the power identity for either reference.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac.Sharp

variable {N : ℕ} {l L U H h T : ℝ}
  {F : ℝ → Configuration N → ℝ} {u : ℝ → Velocity → ℝ}
  {A : ℝ → Configuration N → Configuration N}

theorem product_cost_positive (hn : 0 < N) (hu : ∀ t, 0 < t → FluxBounds (u t) U H) :
    PowerLocal.ReferenceCost (N := N) (fun t => productScore (u t)) T := by
  intro K hK
  obtain ⟨E,hE⟩ := hK.exists_bound_of_continuousOn continuous_energy.continuousOn
  refine ⟨frozenConstant N (E / N) U H,fun s hs V hv =>
    (hu s hs.1).collisionForm_product_le ?_⟩
  change energy V ≤ E / N * N
  rw [div_mul_cancel₀ _ (by positivity : (N : ℝ) ≠ 0)]
  exact (le_abs_self _).trans (hE V hv)

theorem PowerData.balance (d : PowerData l L U H u)
    (ht : ∀ v, ContinuousOn (fun t => u t v) (Ici 0))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hn : 0 < N) (hT : 0 ≤ T)
    (hA : PowerScores F A (min l 1) (envelopeCost l L)) (B : ℝ) :
    PowerBalance F (fun t => tensorDensity (u t)) (fun t => shiftScore (u t) (A t))
      (fun t => productScore (u t)) (fun t => meanRate (u t)) B
      (powerMax (min l 1) (envelopeCost l L)) T :=
  PowerLocal.balance (hA.input T) (d.power_reference ht hs T) (product_cost_positive hn d.flux) hn hT
    ((hA.spatial T).mono fun _ h' => h'.2) (hA.time hT) B

theorem PowerData.smooth_balance (d : PowerData l L U H u)
    (ht : ∀ v, ContinuousOn (fun t => u t v) (Ici 0))
    (hh : 0 < h) (hh' : h ≤ 1) (hn : 0 < N) (hT : 0 ≤ T)
    (hA : PowerScores F A (smoothPowerLower l L) (smoothPowerUpper l L)) (B : ℝ) :
    PowerBalance F (fun t => tensorDensity (smooth h (u t)))
      (fun t => shiftScore (smooth h (u t)) (A t)) (fun t => productScore (smooth h (u t)))
      (fun t => smoothRate h (u t)) B (smoothMax l L) T :=
  PowerLocal.balance (hA.input T) (d.smooth_power_reference ht hh hh' T)
    (product_cost_positive hn (fun t h₁ => (d.smoothed hh hh' t h₁).flux)) hn hT
    ((hA.spatial T).mono fun _ h' => h'.2) (hA.time hT) B

theorem Reference.balance (d : Reference l L U H u)
    (ht : ∀ v, ContinuousOn (fun t => u t v) (Ici 0))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hn : 0 < N) (hT : 0 ≤ T)
    (hA : PowerScores F A (min l 1) (envelopeCost l L)) (B : ℝ) :
    PowerBalance F (fun t => tensorDensity (u t)) (fun t => shiftScore (u t) (A t))
      (fun t => productScore (u t)) (fun t => meanRate (u t)) B
      (powerMax (min l 1) (envelopeCost l L)) T :=
  d.powerData.balance ht hs hn hT hA B

theorem Reference.smooth_balance (d : Reference l L U H u)
    (ht : ∀ v, ContinuousOn (fun t => u t v) (Ici 0))
    (hh : 0 < h) (hh' : h ≤ 1) (hn : 0 < N) (hT : 0 ≤ T)
    (hA : PowerScores F A (smoothPowerLower l L) (smoothPowerUpper l L)) (B : ℝ) :
    PowerBalance F (fun t => tensorDensity (smooth h (u t)))
      (fun t => shiftScore (smooth h (u t)) (A t)) (fun t => productScore (smooth h (u t)))
      (fun t => smoothRate h (u t)) B (smoothMax l L) T :=
  d.powerData.smooth_balance ht hh hh' hn hT hA B

theorem product_cost (hn : 0 < N) (hu : ∀ t, 0 ≤ t → FluxBounds (u t) U H) :
    PowerLocal.ReferenceCost (N := N) (fun t => productScore (u t)) T :=
  product_cost_positive hn (fun t ht => hu t ht.le)

end FengWangKac.Sharp
