import FengWangKac.SharpTailTilt
import FengWangKac.IMSScore
import FengWangKac.Superadditivity

/-!
# Smooth localization of a truncated tilt

The square of a smooth function of the total energy equals one on the
inner sublevel and vanishes beyond twice that energy. The cost of
normalizing the localized tilt is at most log 2 in total entropy.
-/

noncomputable section
open MeasureTheory Real
open scoped ContDiff

namespace FengWangKac.Sharp

variable {N : ℕ} {P G : Configuration N → ℝ} {l L K B p : ℝ}

def tiltRoot (K : ℝ) (V : Configuration N) := smoothTransition (2 - energy V / (K * N))

def tiltWeight (K : ℝ) (N : ℕ) (x : ℝ) := smoothTransition (2 - x / (K * N)) ^ 2

def tiltMass (P G : Configuration N → ℝ) (K B p : ℝ) :=
  imsMass (tiltRoot K) (truncatedTilt P G B p)

def cutoffTilt (P G : Configuration N → ℝ) (K B p : ℝ) :=
  imsDensity (tiltRoot K) (truncatedTilt P G B p)

theorem tiltRoot_smooth (K : ℝ) : ContDiff ℝ ∞ (tiltRoot (N := N) K) :=
  smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_energy.div_const _))

theorem tiltWeight_smooth (K : ℝ) (N : ℕ) : ContDiff ℝ ∞ (tiltWeight K N) :=
  (smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.div_const _))).pow 2

theorem tiltRoot_one (hK : 0 < K) (hn : 0 < N) {V : Configuration N} (hv : V ∈ lowEnergy K N) :
    tiltRoot K V = 1 :=
  smoothTransition.one_of_one_le (by
    have h : energy V / (K * N) ≤ 1 := (div_le_one (by positivity)).mpr hv
    linarith)

theorem tiltRoot_zero (hK : 0 < K) (hn : 0 < N) {V : Configuration N}
    (hv : V ∉ lowEnergy (2 * K) N) : tiltRoot K V = 0 := by
  have h : 2 * K * N < energy V := lt_of_not_ge hv
  exact smoothTransition.zero_of_nonpos (sub_nonpos.mpr
    ((le_div_iff₀ (by positivity)).mpr (by linarith only [h])))

theorem tiltRoot_compact (hK : 0 < K) (hn : 0 < N) :
    HasCompactSupport (tiltRoot (N := N) K) := by
  apply HasCompactSupport.of_support_subset_isCompact (lowEnergy_isCompact (2*K) N)
  exact fun _ hv => Classical.byContradiction fun h => hv (tiltRoot_zero hK hn h)

theorem cutoffTilt_support (P G : Configuration N → ℝ) (hK : 0 < K) (hn : 0 < N) (B p : ℝ) :
    Function.support (cutoffTilt P G K B p) ⊆ lowEnergy (2 * K) N := by
  intro V hv
  by_contra h
  exact (imsDensity_support _ _ hv).2 (tiltRoot_zero hK hn h)

theorem tiltRoot_range (K : ℝ) (V : Configuration N) :
    0 ≤ tiltRoot K V ^ 2 ∧ tiltRoot K V ^ 2 ≤ 1 :=
  ⟨sq_nonneg _,pow_le_one₀ (smoothTransition.nonneg _) (smoothTransition.le_one _)⟩

private def otherRoot (K : ℝ) (V : Configuration N) := √(1 - tiltRoot K V ^ 2)

private theorem root_sum (K : ℝ) (V : Configuration N) :
    tiltRoot K V ^ 2 + otherRoot K V ^ 2 = 1 := by
  rw [otherRoot,sq_sqrt (sub_nonneg.mpr (tiltRoot_range K V).2)]
  ring

private theorem continuous_otherRoot (K : ℝ) : Continuous (otherRoot (N := N) K) :=
  (continuous_const.sub ((tiltRoot_smooth K).continuous.pow 2)).sqrt

theorem PowerEnvelope.cutoffTilt_entropyPair (hP : PowerEnvelope l L P)
    (hG : PowerEnvelope l L G) (hl : 0 < l) (hL : 0 < L) (hz : 0 < truncatedPower P G B p)
    (hm : 0 < tiltMass P G K B p) :
    EntropyPair (cutoffTilt P G K B p) G :=
  imsDensity_entropyPair (hP.tilt_entropyPair hG hl hL hz) (tiltRoot_smooth K).continuous
    (root_sum K) hm

theorem PowerEnvelope.cutoffTilt_cost (hP : PowerEnvelope l L P)
    (hG : PowerEnvelope l L G) (hl : 0 < l) (hL : 0 < L) (hn : 0 < N)
    (hz : 0 < truncatedPower P G B p) (K : ℝ) :
    tiltMass P G K B p * totalEntropy (cutoffTilt P G K B p) G ≤
      totalEntropy (truncatedTilt P G B p) G + log 2 := by
  have ht := hP.tilt_entropyPair hG hl hL hz
  have hr := (tiltRoot_smooth (N := N) K).continuous
  have hs := continuous_otherRoot (N := N) K
  have hm := imsMass_nonneg ht.nonneg (otherRoot K)
  have hu : 0 ≤ imsMass (otherRoot K) (truncatedTilt P G B p) *
      normalizedEntropy (imsDensity (otherRoot K) (truncatedTilt P G B p)) G := by
    rcases hm.eq_or_lt with he|he
    · rw [← he,zero_mul]
    exact mul_nonneg hm (imsDensity_entropyPair ht hs
      (fun V => (add_comm _ _).trans (root_sum K V)) he).entropy_nonneg
  have h := (le_add_of_nonneg_right hu).trans (imsEntropy_le ht hr hs (root_sum K))
  have hn' : 0 < (N : ℝ) := by positivity
  have h' := mul_le_mul_of_nonneg_left h hn'.le
  rw [mul_add,mul_div_cancel₀ _ hn'.ne'] at h'
  rw [totalEntropy_eq hn,totalEntropy_eq hn,mul_left_comm]
  exact h'

theorem cutoffTilt_eq_localized (P G : Configuration N → ℝ) (hK : 0 < K) (hn : 0 < N)
    (hB : 2 * K ≤ B) (p : ℝ) :
    cutoffTilt P G K B p = localizedDensity (tiltWeight K N ∘ energy) (powerDensity P G p)
      (truncatedPower P G B p * tiltMass P G K B p) := by
  funext V
  change tiltRoot K V ^ 2 * truncatedTilt P G B p V / tiltMass P G K B p =
    tiltRoot K V ^ 2 * powerDensity P G p V / (truncatedPower P G B p * tiltMass P G K B p)
  by_cases hv : V ∈ lowEnergy B N
  · rw [truncatedTilt,Set.indicator_of_mem hv,← mul_div_assoc,div_div]
  have hu : V ∉ lowEnergy (2 * K) N :=
    fun h => hv (le_trans h (mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg _)))
  simp [tiltRoot_zero hK hn hu]

end FengWangKac.Sharp
