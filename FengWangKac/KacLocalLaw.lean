import FengWangKac.KacLocalProduction

/-!
# The local particle entropy law

A common bound on the component Fisher informations and two-sided
Gaussian bounds give the local entropy identity for every test whose
support avoids collisions. All estimates here may depend on the number
of particles and the chosen spatial test.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ContDiff

namespace FengWangKac
open KacBump

variable {N : ℕ} {F : ℝ → Configuration N → ℝ}
  {A : ℝ → Configuration N → Configuration N} {C c D d B : ℝ}

theorem IsWeakKacSolution.local_entropy_law (hF : IsWeakKacSolution F)
    (hC : 0 < C) (hc : 0 < c) (hD : 0 < D) (hd : 0 < d) (hB : 0 < B)
    (hb : ∀ t, 0 ≤ t → ∀ᵐ W ∂volume,
      d * exp (-D * energy W) ≤ F t W ∧ F t W ≤ C * exp (-c * energy W))
    (ha : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), HasWeakScore (F t) (A t) ∧
      ∀ i, Integrable (fun V => ‖A t V i‖ ^ 2 * F t V) ∧
        (∫ V, ‖A t V i‖ ^ 2 * F t V) ≤ B) :
    LocalKacEntropyLaw F A := by
  intro χ hχ hk hs
  let K := tsupport χ
  have hK : IsCompact K := hk
  obtain ⟨L,hL,hkl,hl,hu⟩ := exists_particle_buffer hK hs
  obtain ⟨M,hM⟩ := cost_limit hC hc hD hd hB hχ hK (Subset.refl _) hL hkl hl hu
  have he := (ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))).and ha
  have hz := he.mono fun s h => hM (F s) (A s) (hF.integrable (le_of_lt h.1))
    h.2.1 (hb s (le_of_lt h.1)) h.2.2
  refine ⟨hz.mono fun _ hs' => hs'.1,?_⟩
  intro r t hr hrt
  obtain ⟨a,ha',hf⟩ := particleMollify_compact_bounds hC hc hD hd hK
  have hj (s) (h : 0 ≤ s) := localEntropy_mollify_tendsto (hF.integrable h)
    hχ.continuous (subset_tsupport χ) hK (hf _ (hF.integrable h) (hb s h))
  refine limit_time (X := fun n s => costRate χ n (F s)) (B := M) hr hrt
    ((hj r hr).sub (hj t (hr.trans hrt))) ?_ ?_ (hz.mono fun _ h => h.2.1)
  · filter_upwards [hu] with n hn
    obtain ⟨hi,hi'⟩ := hF.localEntropy_mollified hχ.continuous (subset_tsupport χ)
      hK hL hl hn ha' (fun s h => hf _ (hF.integrable h) (hb s h) n) hr hrt
    refine ⟨hi.neg,?_⟩
    unfold costRate
    rw [intervalIntegral.integral_neg,hi',neg_sub]
  · filter_upwards [hu] with n hn
    exact hz.mono fun _ h => h.2.2 n hn

end FengWangKac
