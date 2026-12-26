import FengWangKac.EmpiricalMeasure
import FengWangKac.EmpiricalRate
import FengWangKac.WeakEmpirical
import FengWangKac.OriginalPaperTopology

/-!
# The mean-field limit in Section 1.2

We construct the family of particle laws for all positive counts.
For any such family the bounds imply entropic chaos, strong marginal
convergence, weak convergence of probability measures and convergence
in probability of empirical observables. The estimates are uniform in time.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology

namespace FengWangKac

def ProductEvolution (F : ∀ n, ℝ → Configuration n → ℝ) (f₀ : Velocity → ℝ) : Prop :=
  ∀ n, 0 < n → IsWeakKacSolution (F n) ∧ F n 0 =ᵐ[volume] tensorDensity f₀

structure Propagation (F : ∀ n, ℝ → Configuration n → ℝ)
    (f : ℝ → Velocity → ℝ) : Prop extends ChaosLimits F f where
  exchangeable : ∀ n, 0 < n → ∀ t, 0 ≤ t → ExchangeableDensity (F n t)
  empirical : ∀ t, 0 ≤ t → EmpiricalConvergence (fun n => F n t) (f t)
  uniform : ∀ φ : Velocity → ℝ, Continuous φ → (∀ v, |φ v| ≤ 1) → ∀ ε : ℝ, 0 < ε →
    TendstoUniformlyOn (deviationProbability F f φ ε) (fun _ => 0) atTop (Ici 0)

variable {a : InitialBounds} {f : ℝ → Velocity → ℝ} {F : ∀ n, ℝ → Configuration n → ℝ}

theorem InitialDensity.exists_productEvolution {f₀ : Velocity → ℝ} (hi : InitialDensity a f₀) :
    ∃ F, ProductEvolution F f₀ := by
  have hex (n : ℕ) : ∃ G : ℝ → Configuration n → ℝ, 0 < n →
      IsWeakKacSolution G ∧ G 0 =ᵐ[volume] tensorDensity f₀ := by
    by_cases hn : 0 < n
    · obtain ⟨G,hG,h₀,_⟩ := hi.exists_unique_weak_kac hn
      exact ⟨G,fun _ => ⟨hG,EventuallyEq.of_eq h₀⟩⟩
    exact ⟨0,fun h => (hn h).elim⟩
  choose G hG using hex
  exact ⟨G,hG⟩

theorem ProductEvolution.exchangeable {f₀ : Velocity → ℝ} (hF : ProductEvolution F f₀)
    (hi : InitialDensity a f₀) (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 ≤ t) :
    ExchangeableDensity (F n t) := by
  obtain ⟨h,h₀⟩ := hF n hn
  exact h.exchangeable_of_tensor_ae (fun {_} hG he => h.unique_product hn hi h₀ hG he) h₀ ht

theorem ProductEvolution.propagation (hF : ProductEvolution F (f 0))
    (hi : InitialDensity a (f 0)) {σ} (h : IsClassicalLandauSolution f σ)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ))
    (hb : LocallyBoundedLandau f) : Propagation F f := by
  obtain ⟨K,_,D,_,d,hd,hr⟩ := original_rates a
  have hR (n : ℕ) (hn : 0 < n) : OriginalRates K D d f (F n) :=
    hr hn f σ (F n) hi h hs hb (hF n hn).1 (hF n hn).2
  have hf := (h.upper_trace hi hs hb).local_inputs.positiveDensity
  have hx := hF.exchangeable hi
  have hl := OriginalRates.limits hR hd hf
  refine ⟨hl,hx,?_,fun _ hc hφ _ hε => OriginalRates.empirical_uniform hR hd hf hx hc hφ hε⟩
  intro t ht
  exact (weakChaos_iff_empirical (hl.probability t ht) (hf t ht)
    (fun n hn => hx n hn t ht)).mp (hl.weak t ht)

theorem original_propagation (hi : InitialDensity a (f 0))
    (hp : ∀ t, 0 ≤ t → ∀ v, 0 ≤ f t v)
    (hj : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ))
    (hm : ∀ t, 0 < t → (∫ v, f t v) = 1) (hI : LocallyBoundedFisher f)
    (he : ∀ t, 0 < t → ∀ v,
      deriv (fun s => f s v) t = landauContraction (f t) (f t) v + 8 * π * f t v ^ 2) :
    (∃ G, ProductEvolution G (f 0)) ∧ ∀ G, ProductEvolution G (f 0) → Propagation G f := by
  obtain ⟨σ,h⟩ := (IsLandauSolution.of_mass hp hj hs hm he).exists_frame
  exact ⟨hi.exists_productEvolution,fun _ hF =>
    hF.propagation hi h hs (h.local_norms_of_mass_fisher hi hs hm hI)⟩

theorem weakChaos_iff_empiricalLaw {G : ∀ n, Configuration n → ℝ} {g : Velocity → ℝ}
    (hG : ProbabilityFamily G) (hg : PositiveDensity g)
    (hx : ∀ n, 0 < n → ExchangeableDensity (G n)) :
    WeakChaos hG hg ↔ EmpiricalLawConvergence G hg :=
  (weakChaos_iff_tensor hG hg).trans (tensorChaos_iff_empiricalLaw hG hg hx)

theorem Propagation.empiricalLaw (h : Propagation F f) (t : ℝ) (ht : 0 ≤ t) :
    EmpiricalLawConvergence (fun n => F n t) (h.positive t ht) :=
  (empiricalLaw_iff (h.probability t ht) (h.positive t ht)).mpr (h.empirical t ht)

end FengWangKac
