import FengWangKac.ParticleDissipationLimitIntegral

/-!
# Global spatial dissipation from compact energy tests

For each finite time interval, the endpoint entropies bound the integrated
cost of the increasing truncations of the constant weight one. Monotone
convergence in time shows that the supremum of the truncated spatial
integrals is finite at almost every time. A second monotone convergence
argument at each such time proves spatial integrability of the full cost.

All spatial finiteness assumptions on dissipation concern compact sets or
compact weights. The exceptional set of times may depend on the weight.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology

namespace FengWangKac

variable {N : ℕ} {F : ℝ → Configuration N → ℝ}
  {A : ℝ → Configuration N → Configuration N}

/-- Spatial integrability for each admissible compact test. -/
def CompactKacDissipationFinite (F : ℝ → Configuration N → ℝ)
    (A : ℝ → Configuration N → Configuration N) : Prop :=
  ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → (∀ x, 0 ≤ x → ψ x ∈ Icc 0 1) →
    ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      Integrable (fun V => ψ (energy V) * dissipationDensity (F s) (A s) V)

open ParticleEntropyLimit ParticleDissipationLimit

/-- Only the two endpoint entropies of the interval are used. -/
theorem integrable_dissipation_on_of_compact_weights
    (hF : ∀ s, 0 < s → ∀ᵐ V ∂volume, 0 ≤ F s V) (hN : 0 < N)
    {t : ℝ} (ht : 0 ≤ t)
    (h₀ : Integrable (fun V => F 0 V * log (F 0 V)))
    (ht' : Integrable (fun V => F t V * log (F t V)))
    (hd : CompactKacDissipationFinite F A) (hp : CompactKacEntropyProduction F A) :
    ∀ᵐ s ∂volume.restrict (Ioc 0 t), Integrable (dissipationDensity (F s) (A s)) := by
  let μ := volume.restrict (Ioc 0 t)
  let ψ := fun _ : ℝ => (1 : ℝ)
  have hc : ContDiff ℝ ∞ ψ := contDiff_const
  have hb (x : ℝ) (_hx : 0 ≤ x) : ψ x ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  let χ := truncate ψ
  let D := fun s => dissipationDensity (F s) (A s)
  let W := fun n s (V : Configuration N) => χ n (energy V) * D s V
  let X := fun n s => weightedLoss (χ n) (F s) (A s)
  let a := fun n => weightedEntropy (χ n) (F 0) - weightedEntropy (χ n) (F t)
  have htest (n : ℕ) := hp _ (smooth hc n) (compact ψ n)
    (ParticleEntropyLimit.range hb n) 0 t le_rfl ht
  have hi (n : ℕ) : Integrable (X n) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp (htest n).1
  have hineq (n : ℕ) : (∫ s, X n s ∂μ) ≤ a n := by
    have h := (htest n).2
    rw [intervalIntegral.integral_of_le ht] at h
    exact le_sub_comm.mp h
  have hwi : ∀ᵐ s ∂μ, ∀ n, Integrable (W n s) := by
    apply ae_all_iff.mpr
    intro n
    exact ae_restrict_of_ae_restrict_of_subset (show Ioc 0 t ⊆ Ioi 0 from fun _ h => h.1)
      (hd _ (smooth hc n) (compact ψ n) (ParticleEntropyLimit.range hb n))
  have hpos (s : ℝ) (hs : s ∈ Ioc 0 t) : ∀ᵐ V ∂volume, 0 ≤ D s V := by
    filter_upwards [hF s hs.1] with V hv
    exact div_nonneg (mul_nonneg (collisionForm_nonneg _ _) hv) (Nat.cast_pos.mpr hN).le
  have hwn (s : ℝ) (hs : s ∈ Ioc 0 t) (n : ℕ) : 0 ≤ᵐ[volume] W n s := by
    filter_upwards [hpos s hs] with V hv
    exact mul_nonneg (ParticleEntropyLimit.range hb n _ (energy_nonneg V)).1 hv
  have hwm (s : ℝ) (hs : s ∈ Ioc 0 t) :
      ∀ᵐ V ∂volume, Monotone fun n => W n s V := by
    filter_upwards [hpos s hs] with V hv n m hnm
    exact mul_le_mul_of_nonneg_right (mono hb (energy_nonneg V) hnm) hv
  have hn (n : ℕ) : 0 ≤ᵐ[μ] X n := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact integral_nonneg_of_ae (hwn s hs n)
  have hm : ∀ᵐ s ∂μ, Monotone fun n => X n s := by
    filter_upwards [hwi, ae_restrict_mem measurableSet_Ioc] with s hsi hs n m hnm
    exact integral_mono_ae (hsi n) (hsi m) ((hwm s hs).mono fun _ hv => hv hnm)
  have hlim := (entropy_limit hc hb h₀).sub (entropy_limit hc hb ht')
  have hsup := ae_finite_sup (a := a) hi hn hm hlim hineq
  filter_upwards [hwi, ae_restrict_mem measurableSet_Ioc, hsup] with s hsi hs hs'
  refine integrable_of_finite_sup (Y := D s) (X := fun n => W n s)
    hsi (hwn s hs) (hwm s hs) ?_ hs'
  filter_upwards with V
  apply tendsto_const_nhds.congr'
  filter_upwards [eventual ψ (energy_nonneg V)] with n he
  change D s V = truncate ψ n (energy V) * D s V
  rw [he, show ψ (energy V) = 1 from rfl, one_mul]

/-- Under compact production and finite entropy, spatial integrability at
each compact weight is equivalent to global spatial integrability almost
everywhere in time. This step uses only nonnegativity of the densities. -/
theorem compactKacDissipationFinite_iff
    (hF : ∀ s, 0 < s → ∀ᵐ V ∂volume, 0 ≤ F s V) (hN : 0 < N)
    (hf : ∀ t, 0 ≤ t → Integrable (fun V => F t V * log (F t V)))
    (hp : CompactKacEntropyProduction F A) :
    CompactKacDissipationFinite F A ↔
      ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), Integrable (dissipationDensity (F s) (A s)) := by
  constructor
  · intro hd
    have hI : (⋃ n : ℕ, Ioc (0 : ℝ) n) = Ioi 0 :=
      iUnion_Ioc_eq_Ioi_self_iff.mpr fun x _ => exists_nat_ge x
    rw [← hI, ae_restrict_iUnion_iff]
    intro n
    exact integrable_dissipation_on_of_compact_weights hF hN (Nat.cast_nonneg n)
      (hf 0 le_rfl) (hf n (Nat.cast_nonneg n)) hd hp
  · intro hd ψ hc _ hb
    exact hd.mono fun _ hs => weighted_integrable hc hb hs

/-- The same implication in a form directly usable with nonnegative
densities and explicit spatial finiteness at compact weights. -/
theorem integrable_dissipation_of_compact_weights
    (hF : ∀ s, 0 < s → ∀ᵐ V ∂volume, 0 ≤ F s V) (hN : 0 < N)
    (hf : ∀ t, 0 ≤ t → Integrable (fun V => F t V * log (F t V)))
    (hd : CompactKacDissipationFinite F A) (hp : CompactKacEntropyProduction F A) :
    ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), Integrable (dissipationDensity (F s) (A s)) :=
  (compactKacDissipationFinite_iff hF hN hf hp).mp hd

/-- It suffices that each compact set have its own exceptional null set
of times. Apply the hypothesis to the support of a single test. -/
theorem CompactKacDissipationFinite.of_compact_sets
    (hd : ∀ K : Set (Configuration N), IsCompact K →
      ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), IntegrableOn (dissipationDensity (F s) (A s)) K) :
    CompactKacDissipationFinite F A := by
  intro ψ hc hk hb
  let K := tsupport (ψ ∘ energy (N := N))
  have hK : IsCompact K := hasCompactSupport_comp_energy hk
  filter_upwards [hd K hK] with s hs
  refine (weighted_integrable hc hb (hs.integrable_indicator hK.measurableSet)).congr ?_
  filter_upwards with V
  by_cases h : V ∈ K
  · rw [indicator_of_mem h]
  · have hz : (ψ ∘ energy) V = 0 := image_eq_zero_of_notMem_tsupport h
    change ψ (energy V) = 0 at hz
    rw [hz,zero_mul,zero_mul]

/-- Compact production and local integrability suffice for a weak solution. -/
theorem integrable_dissipation_of_compact (hF : IsWeakKacSolution F) (hN : 0 < N)
    (hf : ∀ t, 0 ≤ t → Integrable (fun V => F t V * log (F t V)))
    (hd : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      LocallyIntegrable (dissipationDensity (F s) (A s)))
    (hp : CompactKacEntropyProduction F A) :
    ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), Integrable (dissipationDensity (F s) (A s)) := by
  refine integrable_dissipation_of_compact_weights (fun s hs => hF.nonneg s hs.le)
    hN hf (.of_compact_sets ?_) hp
  intro K hK
  exact hd.mono fun _ hs => hs.integrableOn_isCompact hK

/-- The complete weighted law follows from spatially local assumptions. -/
theorem WeightedKacEntropyLaw.of_compact_local (hF : IsWeakKacSolution F) (hN : 0 < N)
    (hf : ∀ t, 0 ≤ t → Integrable (fun V => F t V * log (F t V)))
    (hd : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      LocallyIntegrable (dissipationDensity (F s) (A s)))
    (hp : CompactKacEntropyProduction F A) : WeightedKacEntropyLaw F A :=
  .of_compact hF hN hf (integrable_dissipation_of_compact hF hN hf hd hp) hp

end FengWangKac
