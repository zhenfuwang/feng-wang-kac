import FengWangKac.SharpTailStatic
import FengWangKac.SharpPowerEntropy

/-!
# A common exponent for both power estimates

Weakening the Gaussian parameters and enlarging the coefficient in the
tilted bound allows the same moving power to be used for the original
and smoothed products. In particular the integrated collision cost
retains the very same exponent as the two moment estimates.
-/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac.Sharp

variable {N : ℕ} {l L a b C D K T : ℝ}
  {P G : ℝ → Configuration N → ℝ} {A : ℝ → Configuration N → Configuration N}

theorem PowerEnvelope.weaken {F : Configuration N → ℝ}
    (h : PowerEnvelope l L F) (ha : a ≤ l) (hb : L ≤ b) :
    PowerEnvelope a b F := by
  refine ⟨h.mass,?_⟩
  filter_upwards [h.bounds] with V hv
  have he := (Nat.cast_nonneg N).trans (energy_ge_count V)
  exact ⟨(exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hb) he)).trans hv.1,
    hv.2.trans (exp_le_exp.mpr (sub_le_sub (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg N))
      (mul_le_mul_of_nonneg_right ha he)))⟩

theorem PowerProfiles.weaken (h : PowerProfiles P G l L T) (ha : a ≤ l) (hb : L ≤ b) :
    PowerProfiles P G a b T :=
  ⟨fun s hs => (h.envelope s hs).weaken ha hb,
    fun s hs => (h.reference s hs).weaken ha hb,h.initial⟩

theorem PowerComparison.weaken (h : PowerComparison P G A C K (powerMax l L) T)
    (hf : PowerProfiles P G l L T) (hl : 0 < l) (hL : 0 < L)
    (hn : 0 < N) (hK : powerThreshold l L ≤ K)
    (ha : a ≤ l) (hb : L ≤ b) (hc : C ≤ D) :
    PowerComparison P G A D K (powerMax a b) T := by
  have hp : powerMax a b ≤ powerMax l L := by
    apply add_le_add le_rfl
    exact min_le_min le_rfl (div_le_div₀ hl.le ha (by positivity)
      (mul_le_mul_of_nonneg_left hb zero_le_two))
  intro B hB
  obtain ⟨I,hc',hi⟩ := h B hB
  have hsub : Ioc 1 (powerMax a b) ⊆ Ioc 1 (powerMax l L) := Ioc_subset_Ioc_right hp
  refine ⟨I,⟨fun p h => hc'.spatial p (hsub h),fun p v h =>
    hc'.chain p v (fun t ht => hsub (h t ht))⟩,?_⟩
  unfold TiltEstimate at *
  filter_upwards [hi,ae_restrict_mem measurableSet_Ioc] with t ht ht'
  intro p hq
  have h₁ := Ioc_subset_Icc_self ht'
  have hz := hf.positive hl hL hn (hK.trans hB) h₁ (Ioc_subset_Icc_self (hsub hq))
  have he := (hf.envelope t h₁).tilt_entropyPair (hf.reference t h₁) hl hL hz
  have h₂ : 0 ≤ totalEntropy (truncatedTilt (P t) (G t) B p) (G t) := by
    rw [totalEntropy_eq hn]
    exact mul_nonneg (Nat.cast_nonneg _) he.entropy_nonneg
  exact (ht p (hsub hq)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (add_nonneg h₂ zero_le_one)))

structure GlobalPowerEstimate (P G : ℝ → Configuration N → ℝ)
    (A : ℝ → Configuration N → Configuration N) (T p M : ℝ) : Prop where
  moments : ∀ t ∈ Icc 0 T, Integrable (powerDensity (P t) (G t) p) ∧
    (∫ V, powerDensity (P t) (G t) p V) ≤ M
  spatial : ∀ᵐ s ∂volume.restrict (Ioc 0 T), Integrable (powerLossDensity (P s) (G s) (A s) p)
  time : IntervalIntegrable (fun s => ∫ V, powerLossDensity (P s) (G s) (A s) p V) volume 0 T
  loss : (∫ s in (0:ℝ)..T, ∫ V, powerLossDensity (P s) (G s) (A s) p V) ≤ M

def globalEstimateBound (l L C T : ℝ) := globalMomentBound l L C T + |globalLossBound l L C T|

theorem globalEstimateBound_pos (l L C T : ℝ) : 0 < globalEstimateBound l L C T :=
  add_pos_of_pos_of_nonneg (exp_pos _) (abs_nonneg _)

theorem PowerComparison.estimate (h : PowerComparison P G A C K (powerMax l L) T)
    (hf : PowerProfiles P G l L T) (hl : 0 < l) (hL : 0 < L)
    (hn : 0 < N) (hK : powerThreshold l L ≤ K)
    (ha : a ≤ l) (hb : L ≤ b) (hc : C ≤ D)
    (ha' : 0 < a) (hb' : 0 < b) (hD : 0 ≤ D) (hT : 0 ≤ T) :
    GlobalPowerEstimate P G A T (globalPower a b D T) (globalEstimateBound a b D T) := by
  have hd := h.weaken hf hl hL hn hK ha hb hc
  obtain ⟨hi,hs,ht,he⟩ := (hf.weaken ha hb).global_estimate ha' hb' hD hT hn hd
  refine ⟨fun t h => ⟨(hi t h).1,(hi t h).2.trans
    (le_add_of_nonneg_right (abs_nonneg _))⟩,hs,ht,?_⟩
  exact he.trans ((le_abs_self _).trans (le_add_of_nonneg_left (exp_pos _).le))

end FengWangKac.Sharp
