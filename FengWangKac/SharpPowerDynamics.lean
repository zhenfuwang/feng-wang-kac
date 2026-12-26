import FengWangKac.SharpPowerLoss
import FengWangKac.SharpPowerMoving
import FengWangKac.SharpTailBounds

/-!
# Evolution of the logarithmic power integral on an energy sublevel

This file separates the chain rule from the estimate on the tilted defect.
The Gaussian envelopes give all the static hypotheses needed to apply the
scalar comparison, including the entropy formula and supporting lines.
-/

noncomputable section
open Real Set MeasureTheory

namespace FengWangKac.Sharp

variable {N : ℕ} {l L C p₀ K B T : ℝ}
  {P G : ℝ → Configuration N → ℝ} {A : ℝ → Configuration N → Configuration N}
  {I : ℝ → ℝ → ℝ}

/-- Integrated chain rule along a variable power. The function I is the
defect averaged against the normalized tilt at this cutoff. -/
structure PowerChainRule (P G : ℝ → Configuration N → ℝ)
    (A : ℝ → Configuration N → Configuration N) (B p₀ T : ℝ) (I : ℝ → ℝ → ℝ) : Prop where
  spatial : ∀ p ∈ Ioc 1 p₀, ∀ᵐ t ∂volume.restrict (Ioc 0 T),
    Integrable (tiltCostDensity (P t) (G t) (A t) B p)
  chain : ∀ p v : ℝ → ℝ, (∀ t ∈ Icc 0 T, p t ∈ Ioc 1 p₀) →
    (∀ t ∈ Icc 0 T, HasDerivAt p (v t) t) →
    ContinuousOn v (Icc 0 T) →
    let j := fun t => tiltCost (P t) (G t) (A t) B (p t)
    let g := fun t => powerRate (p t) (v t) (tiltSlope (P t) (G t) B (p t)) (j t) (I t (p t))
    IntervalIntegrable g volume 0 T ∧ IntervalIntegrable j volume 0 T ∧
      ∀ t ∈ Icc 0 T, log (truncatedPower (P t) (G t) B (p t)) =
        log (truncatedPower (P 0) (G 0) B (p 0)) + ∫ s in (0 : ℝ)..t, g s

def TiltEstimate (P G : ℝ → Configuration N → ℝ) (A : ℝ → Configuration N → Configuration N)
    (B C p₀ T : ℝ) (I : ℝ → ℝ → ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ p ∈ Ioc 1 p₀,
    I t p ≤ tiltCost (P t) (G t) (A t) B p / 4 +
      C * ((∫ V, entropyDensity (truncatedTilt (P t) (G t) B p) (G t) V) + 1)

/-- Hypotheses on the two evolving laws, common to every larger cutoff. -/
structure PowerProfiles (P G : ℝ → Configuration N → ℝ) (l L T : ℝ) : Prop where
  envelope : ∀ t ∈ Icc 0 T, PowerEnvelope l L (P t)
  reference : ∀ t ∈ Icc 0 T, PowerEnvelope l L (G t)
  initial : P 0 =ᵐ[volume] G 0

theorem PowerProfiles.positive (h : PowerProfiles P G l L T)
    (hl : 0 < l) (hL : 0 < L) (hn : 0 < N) (hb : powerThreshold l L ≤ B)
    {t p : ℝ} (ht : t ∈ Icc 0 T) (hp : p ∈ Icc 1 (powerMax l L)) :
    0 < truncatedPower (P t) (G t) B p :=
  (power_tail_bounds hl hL (h.envelope _ ht) (h.reference _ ht)
    hn hp.1 hp.2 hb le_rfl).pos

theorem PowerProfiles.evolution (h : PowerProfiles P G l L T)
    (hl : 0 < l) (hL : 0 < L) (hn : 0 < N) (hT : 0 ≤ T) (hb : powerThreshold l L ≤ B)
    (hc : PowerChainRule P G A B (powerMax l L) T I)
    (hi : TiltEstimate P G A B C (powerMax l L) T I) :
    PowerEvolution C (powerMax l L * log 2) (powerMax l L) T
      (fun t p => log (truncatedPower (P t) (G t) B p))
      (fun t => tiltSlope (P t) (G t) B)
      (fun t => tiltCost (P t) (G t) (A t) B) I := by
  have hz := fun {t p} (ht : t ∈ Icc 0 T) (hp : p ∈ Icc 1 (powerMax l L)) =>
    h.positive hl hL hn hb ht hp
  constructor
  · intro p hp
    refine log_nonpos (hz ⟨le_rfl,hT⟩ hp).le ?_
    refine le_trans ?_ ((h.reference 0 ⟨le_rfl,hT⟩).truncatedPower_self_le B p)
    apply le_of_eq
    unfold truncatedPower
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae h.initial] with V hv
    rw [powerDensity,powerDensity,hv]
  · intro t ht
    exact log_nonpos (hz ht ⟨le_rfl,(powerMax_gt_one hl hL).le⟩).le
      ((h.envelope _ ht).truncatedPower_one_le (h.reference _ ht) B)
  · intro t ht p hp
    rw [← neg_mul]
    exact (power_tail_bounds hl hL (h.envelope _ ht) (h.reference _ ht)
      hn hp.1 hp.2 hb le_rfl).log_lower
  · intro t ht p hp q hq
    exact (h.envelope _ ht).tilt_supporting_line (h.reference _ ht) hl hL (hz ht hp) (hz ht hq)
  intro p v hp hv hcont
  obtain ⟨hg,hj,he⟩ := hc.chain p v hp hv hcont
  refine ⟨hg,hj,he,?_⟩
  filter_upwards [hi,ae_restrict_mem measurableSet_Ioc] with t hti hto
  have ht : t ∈ Icc 0 T := Ioc_subset_Icc_self hto
  have hz' := hz ht (Ioc_subset_Icc_self (hp t ht))
  have hi' := hti (p t) (hp t ht)
  rw [(h.envelope _ ht).tilt_entropy (h.reference _ ht) hl hL hz'] at hi'
  exact ⟨(h.envelope _ ht).tiltCost_nonneg (h.reference _ ht) hz' _,hi'⟩

end FengWangKac.Sharp
