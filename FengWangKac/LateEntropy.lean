import FengWangKac.LateFloor
import FengWangKac.ShortTailBranch
import FengWangKac.LandauLocalRates

/-!
# Lemma 3.3 after the initial layer

All constants are chosen before the initial entropy, initial Fisher
information and initial logarithmic derivative bounds. The intermediate
entropy finiteness argument can use all five parameters.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac

open ShortTail LocalizedFlow

theorem entropy_pair_of_product {n : ℕ} (hn : 0 < n)
    {a : InitialBounds} {f : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
    {F : ℝ → Configuration n → ℝ}
    (hi : InitialDensity a (f 0)) (h : IsClassicalLandauSolution f σ)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ))
    (hb : LocallyBoundedLandau f) (hF : IsWeakKacSolution F)
    (h₀ : F 0 = tensorDensity (f 0)) (t : ℝ) (ht : 0 ≤ t) :
    EntropyPair (F t) (tensorDensity (f t)) := by
  obtain ⟨b,hb'⟩ := LandauUpperTrace.classical_inputs a
  obtain ⟨_,hl,_,hU,_,_,_,_,he⟩ := envelope_estimates a b
  have hf := hb' f (h.upper_trace hi hs hb)
  let s : LocalizedFlow n := ⟨f,F,0⟩
  have he' := he hn s hf hF h₀ (hF.product_envelope hn hi (Filter.EventuallyEq.of_eq h₀))
  exact he'.toCore.entropyPair hn hl hU t ht

theorem high_energy_entropy_after_short {L : ℝ} (hL : 0 < L) :
    ∃ C > (0:ℝ), ∀ {a : InitialBounds}, a.L₀ = L → ∀ {n : ℕ}, 0 < n → ∀ f σ F,
      InitialDensity a (f 0) → IsClassicalLandauSolution f σ →
      ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ) →
      LocallyBoundedLandau f → IsWeakKacSolution (N := n) F →
      F 0 = tensorDensity (f 0) → ∀ t, 1/(128*π*L) ≤ t →
      discarded L (f 0) n * normalizedEntropy
        (localizedDensity (ShortTail.weight L) (F t) (discarded L (f 0) n))
        (tensorDensity (f t)) ≤ C * exp (-2 * (n:ℝ)) := by
  obtain ⟨B,hB,hl⟩ := LocalLandauInputs.lower_after_short hL
  refine ⟨lateConstant L B,lateConstant_pos hL hB.le,?_⟩
  intro a ha n hn f σ F hi h hs hb hF h₀ t ht
  subst L
  have ht' : 0 ≤ t := le_trans (by positivity) ht
  have hf := (h.upper_trace hi hs hb).local_inputs
  exact branch_entropy hF hn hi h₀ t ht'
    (entropy_pair_of_product hn hi h hs hb hF h₀ t ht') hB.le (hl rfl f hf t ht)

end FengWangKac
