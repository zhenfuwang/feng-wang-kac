import FengWangKac.KacDiagonalTimeInterval

/-!
# Recovering compact energy production from the local entropy law

A time-uniform Gaussian comparison bounds the density on each fixed
energy support. The local entropy law can then be extended across the
collision diagonals. The result supplies both spatial integrability at
each compact weight and the corresponding entropy inequality.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff

namespace FengWangKac

variable {N : ℕ} {F : ℝ → Configuration N → ℝ}
  {A : ℝ → Configuration N → Configuration N} {C c D d : ℝ}

namespace KacDiagonal

/-- The mollified comparisons hold uniformly in the smoothing radius,
so almost everywhere convergence gives the same compact bounds for F. -/
theorem compact_bounds (hF : IsWeakKacSolution F)
    (hC : 0 < C) (hc : 0 < c) (hD : 0 < D) (hd : 0 < d)
    (he : ∀ t, 0 ≤ t → ∀ᵐ V ∂volume,
      d * exp (-D * energy V) ≤ F t V ∧ F t V ≤ C * exp (-c * energy V))
    {K : Set (Configuration N)} (hK : IsCompact K) :
    ∃ a > (0 : ℝ), ∀ t, 0 ≤ t → ∀ᵐ V ∂volume, V ∈ K → a ≤ F t V ∧ F t V ≤ C := by
  obtain ⟨a,ha,hb⟩ := particleMollify_compact_bounds hC hc hD hd hK
  refine ⟨a,ha,?_⟩
  intro t ht
  have hi := hF.integrable ht
  filter_upwards [particleMollify_ae_tendsto hi.locallyIntegrable] with V hv hV
  have h (n : ℕ) := hb (F t) hi (he t ht) n V hV
  exact ⟨ge_of_tendsto' hv (fun n => (h n).1),le_of_tendsto' hv (fun n => (h n).2)⟩

end KacDiagonal

/-- Removal of the collision cutoff. The hypotheses concern the local
law, the density envelopes and the endpoint entropy. No spatial or temporal
integrability of the full collision dissipation is assumed. -/
theorem LocalKacEntropyLaw.compact (h : LocalKacEntropyLaw F A) (hN : 0 < N)
    (hF : IsWeakKacSolution F)
    (hC : 0 < C) (hc : 0 < c) (hD : 0 < D) (hd : 0 < d)
    (he : ∀ t, 0 ≤ t → ∀ᵐ V ∂volume,
      d * exp (-D * energy V) ≤ F t V ∧ F t V ≤ C * exp (-c * energy V))
    (hf : ∀ t, 0 ≤ t → Integrable (fun V => F t V * log (F t V))) :
    CompactKacDissipationFinite F A ∧ CompactKacEntropyProduction F A := by
  constructor
  · intro ψ hψ hk hb
    have hK : IsCompact (tsupport (ψ ∘ energy (N := N))) := hasCompactSupport_comp_energy hk
    obtain ⟨a,ha,hb'⟩ := KacDiagonal.compact_bounds hF hC hc hD hd he hK
    have hI : (⋃ n : ℕ, Ioc (0 : ℝ) n) = Ioi 0 :=
      iUnion_Ioc_eq_Ioi_self_iff.mpr fun x _ => exists_nat_ge x
    rw [← hI,ae_restrict_iUnion_iff]
    intro n
    exact (KacDiagonal.interval h hN hψ hk hb ha hb' le_rfl (Nat.cast_nonneg n)
      (hf 0 le_rfl) (hf n (Nat.cast_nonneg n))).1
  · intro ψ hψ hk hb r t hr hrt
    have hK : IsCompact (tsupport (ψ ∘ energy (N := N))) := hasCompactSupport_comp_energy hk
    obtain ⟨a,ha,hb'⟩ := KacDiagonal.compact_bounds hF hC hc hD hd he hK
    exact (KacDiagonal.interval h hN hψ hk hb ha hb' hr hrt
      (hf r hr) (hf t (hr.trans hrt))).2

/-- For product data the weak evolution provides the two envelopes and
the finite absolute entropy needed in the compact production theorem. -/
theorem LocalKacEntropyLaw.compact_product {a : InitialBounds} {f : Velocity → ℝ}
    (h : LocalKacEntropyLaw F A) (hN : 0 < N) (hF : IsWeakKacSolution F)
    (hw : WeakKacWellPosed N) (hi : InitialDensity a f) (hinit : F 0 = tensorDensity f) :
    CompactKacDissipationFinite F A ∧ CompactKacEntropyProduction F A := by
  obtain ⟨C,hC,c,hc,D,hD,d,hd,he⟩ := hF.gaussian_envelope hw hi hinit
  exact h.compact hN hF hC hc hD hd he (hF.integrable_mul_log hw hi hinit)

/-- Removing the diagonal cutoff and then the energy cutoff yields
global dissipation integrability and the full weighted H-theorem. -/
theorem LocalKacEntropyLaw.weighted_product {a : InitialBounds} {f : Velocity → ℝ}
    (h : LocalKacEntropyLaw F A) (hN : 0 < N) (hF : IsWeakKacSolution F)
    (hw : WeakKacWellPosed N) (hi : InitialDensity a f) (hinit : F 0 = tensorDensity f) :
    (∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), Integrable (dissipationDensity (F s) (A s))) ∧
      WeightedKacEntropyLaw F A := by
  obtain ⟨hd,hp⟩ := h.compact_product hN hF hw hi hinit
  have hf := hF.integrable_mul_log hw hi hinit
  have hdi := integrable_dissipation_of_compact_weights (fun s hs => hF.nonneg s hs.le)
    hN hf hd hp
  exact ⟨hdi,WeightedKacEntropyLaw.of_compact hF hN hf hdi hp⟩

end FengWangKac
