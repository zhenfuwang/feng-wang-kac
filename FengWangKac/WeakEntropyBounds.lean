import FengWangKac.NormalizedMarginal
import FengWangKac.WeakParticleRates

/-!
# Entropy finiteness and the exact marginal entropy chain for weak solutions
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff

namespace FengWangKac

open LocalizedFlow

variable {n k : ℕ} {a : InitialBounds} {f : ℝ → Velocity → ℝ}
  {σ : ℝ → Velocity → DiffusionFrame} {F : ℝ → Configuration n → ℝ}

/-- Boundedness is supplied separately so that real suprema over all
nonnegative times can also be used as upper bounds on each slice. -/
theorem weak_entropy_bounds (hn : 0 < n)
    (hi : InitialDensity a (f 0)) (h : IsClassicalLandauSolution f σ)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ))
    (hb : LocallyBoundedLandau f) (hF : IsWeakKacSolution F)
    (h₀ : F 0 =ᵐ[volume] tensorDensity (f 0)) :
    (∀ t, 0 ≤ t → EntropyPair (F t) (tensorDensity (f t))) ∧
    BddAbove ((fun t => normalizedEntropy (F t) (tensorDensity (f t))) '' Ici 0) ∧
    ∀ {k : ℕ}, 0 < k → ∀ hkn : k ≤ n,
      BddAbove ((fun t => ∫ x, |marginalDensity hkn (F t) x - tensorDensity (f t) x|) '' Ici 0) := by
  obtain ⟨G,hG,hinit,hu,hg⟩ := hi.exists_unique_weak_kac hn
  have heq := hu hF ((EventuallyEq.of_eq hinit).trans h₀.symm)
  obtain ⟨b,hb'⟩ := LandauUpperTrace.classical_inputs a
  obtain ⟨l,hl,U,hU,_,_,_,_,he⟩ := envelope_estimates a b
  have hf := hb' f (h.upper_trace hi hs hb)
  let s : LocalizedFlow n := ⟨f,G,0⟩
  have hc := (he hn s hf hG hinit hg).toCore
  refine ⟨?_,⟨entropyCeiling l U,?_⟩,?_⟩
  · intro t ht
    have hp := hc.entropyPair hn hl hU t ht
    refine ⟨hF.nonneg t ht,hp.pos,hF.mass t ht,hp.reference_mass,hp.integrable.congr ?_⟩
    filter_upwards [heq t ht] with V hv
    change entropyDensity (G t) (tensorDensity (f t)) V = _
    simp only [entropyDensity,hv]
  · rintro _ ⟨t,ht,rfl⟩
    exact (normalizedEntropy_congr_left (heq t ht) _).symm.trans_le (hc.ceiling hn hl hU t ht)
  intro k hk hkn
  refine ⟨√(4*k*entropyCeiling l U),?_⟩
  rintro _ ⟨t,ht,rfl⟩
  exact (marginal_distance_congr (heq t ht) hkn _).symm.trans_le
    ((hc.marginal hl hU hk hkn t ht).trans (sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (hc.ceiling hn hl hU t ht) (by positivity))))

end FengWangKac
