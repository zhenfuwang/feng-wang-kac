import FengWangKac.SharpDualScoreMajor

/-! # Removing the regularization from each scalar score test -/

noncomputable section
open MeasureTheory Real Finset Filter Topology
open scoped InnerProductSpace
namespace FengWangKac.Sharp.DualFlux.Split

variable {N n m : ℕ} {e : Split N n m} {ε : ℝ}
  {P : Configuration N → ℝ} {S : Configuration N → Configuration N}
  {q : Configuration n → AffineMode} {z : AffineMode} {w : Configuration n → ℝ}

structure TestData (e : Split N n m) (P : Configuration N → ℝ)
    (S : Configuration N → Configuration N) (q : Configuration n → AffineMode) : Prop where
  int : Integrable P
  pos : 0 ≤ᵐ[volume] P
  ell_pos : ∀ᵐ V ∂volume, 0 < ell (active e V)
  score : AEMeasurable S volume
  meas : Measurable q
  major : Integrable (scoreMajor e P S q)

def scalarTest (e : Split N n m) (P : Configuration N → ℝ) (S : Configuration N → Configuration N)
    (z : AffineMode) (w : Configuration n → ℝ) (ε : ℝ) (V : Configuration N) :=
  w (passive e V) * scorePair e S ε (fun _ => z) V * P V

theorem TestData.scalar_meas (h : TestData e P S q) (hm : Measurable w)
    (z : AffineMode) (ε : ℝ) : AEStronglyMeasurable (scalarTest e P S z w ε) volume := by
  have hw := hm.comp (passive_smooth e).continuous.measurable
  have hc := compensator_measurable e ε (measurable_const (a := z))
  have hp := continuous_pairing.measurable.comp_aemeasurable (h.score.prodMk hc.aemeasurable)
  exact ((hw.aemeasurable.mul hp).mul h.int.aemeasurable).aestronglyMeasurable

theorem TestData.scalar_bound (h : TestData e P S q) (hε : 0 ≤ ε)
    (hw : ∀ X, |w X| ≤ ‖q X‖) (hz : ‖z‖ = 1) :
    ∀ᵐ V ∂volume, ‖scalarTest e P S z w ε V‖ ≤ scoreMajor e P S q V := by
  filter_upwards [h.pos,h.ell_pos] with V hp he
  exact scoreMajor_bound (P := P) hε V he hp hw hz S

theorem TestData.scalar_int (h : TestData e P S q) (hε : 0 ≤ ε)
    (hm : Measurable w) (hw : ∀ X, |w X| ≤ ‖q X‖) (hz : ‖z‖ = 1) :
    Integrable (scalarTest e P S z w ε) :=
  h.major.mono' (h.scalar_meas hm z ε) (h.scalar_bound hε hw hz)

theorem scalar_continuous (e : Split N n m) (V : Configuration N)
    (he : 0 < ell (active e V)) :
    ContinuousAt (fun ε => scalarTest e P S z w ε V) 0 := by
  simp only [scalarTest,scorePair_eq]
  have hu := (regInv_continuousAt_zero he).clm_apply (continuousAt_const (y := z))
  unfold ContinuousAt
  refine (tendsto_const_nhds.mul ((tendsto_finset_sum _ ?_).div_const _)).mul tendsto_const_nhds
  intro j _
  exact tendsto_const_nhds.inner (tendsto_const_nhds.smul
    (((affine (V (right e j))).continuous.tendsto _).comp hu.tendsto))

theorem TestData.scalar_limit (h : TestData e P S q)
    (hm : Measurable w) (hw : ∀ X, |w X| ≤ ‖q X‖) (hz : ‖z‖ = 1) :
    Tendsto (fun ε => ∫ V, scalarTest e P S z w ε V) (𝓝[>] 0)
      (𝓝 (∫ V, scalarTest e P S z w 0 V)) := by
  refine tendsto_integral_filter_of_dominated_convergence (scoreMajor e P S q)
    (Eventually.of_forall (h.scalar_meas hm z)) ?_ h.major ?_
  · filter_upwards [eventually_mem_nhdsWithin] with ε hε
    exact h.scalar_bound (le_of_lt hε) hw hz
  filter_upwards [h.ell_pos] with V he
  exact (scalar_continuous (P := P) (S := S) (z := z) (w := w) e V he).continuousWithinAt

end FengWangKac.Sharp.DualFlux.Split
