import FengWangKac.LandauLocalRates
import FengWangKac.KacWeakUniqueness
import FengWangKac.LandauMarginalUniqueness

/-!
# Pointwise uniqueness of the classical Landau solution

For each particle count construct one weak particle solution from the
common product initial datum. Corollary 1.4 controls its first marginal
against either classical density. Sending the count to infinity at each
fixed time identifies the densities, even if their diffusion frames differ.
-/

noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace FengWangKac.IsClassicalLandauSolution

variable {a : InitialBounds} {f g : ℝ → Velocity → ℝ}
    {σ τ : ℝ → Velocity → DiffusionFrame}

private theorem slice_continuity (hf : IsClassicalLandauSolution f σ)
    (t : ℝ) (ht : 0 ≤ t) : Continuous (f t) :=
  hf.continuous.comp_continuous (continuous_const.prodMk continuous_id)
    (fun _ => ⟨ht, mem_univ _⟩)

/-- Equality almost everywhere of the initial densities suffices.
The conclusion is equality of the full velocity functions at every time. -/
theorem eqOn_of_local_norms (hf : IsClassicalLandauSolution f σ)
    (hg : IsClassicalLandauSolution g τ) (hi : InitialDensity a (f 0))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ))
    (hs' : ContDiffOn ℝ ∞ (Function.uncurry g) (Ioi 0 ×ˢ univ))
    (hb : LocallyBoundedLandau f) (hb' : LocallyBoundedLandau g)
    (h₀ : f 0 =ᵐ[volume] g 0) : EqOn f g (Ici 0) := by
  have he := Measure.eq_of_ae_eq h₀ (hf.slice_continuity 0 le_rfl) (hg.slice_continuity 0 le_rfl)
  have hi' : InitialDensity a (g 0) := he ▸ hi
  obtain ⟨K,_,hr⟩ := finite_rates_of_local_norms a
  intro t ht
  rcases (show 0 ≤ t from ht).eq_or_lt with rfl | ht'
  · exact he
  obtain ⟨_,ib⟩ := hb t ht'
  obtain ⟨_,ib'⟩ := hb' t ht'
  refine eq_of_common_first_marginals (hf.slice_continuity t ht'.le) (hg.slice_continuity t ht'.le)
    (ib t ht' le_rfl).1 (ib' t ht' le_rfl).1 K t ?_
  intro n hn
  obtain ⟨F,hF,hinit,huniq,_⟩ := hi.exists_unique_weak_kac (show 0 < n from hn)
  have hf' := hr hn f σ F hi hf hs hb hF hinit huniq
  have hg' := hr hn g τ F hi' hg hs' hb' hF (by rw [← he]; exact hinit) huniq
  refine ⟨F t,hF.integrable ht,?_,?_⟩
  · simpa only [Nat.cast_one] using (hf' t ht).2 Nat.one_pos hn
  · simpa only [Nat.cast_one] using (hg' t ht).2 Nat.one_pos hn

/-- Pointwise uniqueness under the hypotheses of the finite-time rates. -/
theorem unique_of_local_norms (hf : IsClassicalLandauSolution f σ)
    (hg : IsClassicalLandauSolution g τ) (hi : InitialDensity a (f 0))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ))
    (hs' : ContDiffOn ℝ ∞ (Function.uncurry g) (Ioi 0 ×ˢ univ))
    (hb : LocallyBoundedLandau f) (hb' : LocallyBoundedLandau g)
    (h₀ : f 0 = g 0) (t : ℝ) (ht : 0 ≤ t) (v : Velocity) : f t v = g t v :=
  congrFun (hf.eqOn_of_local_norms hg hi hs hs' hb hb' (Filter.EventuallyEq.of_eq h₀) ht) v

end FengWangKac.IsClassicalLandauSolution
