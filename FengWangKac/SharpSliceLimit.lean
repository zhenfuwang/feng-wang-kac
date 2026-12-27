import FengWangKac.SharpSliceEntropy
import FengWangKac.SharpSliceProducts
import FengWangKac.SharpSliceTransport
import FengWangKac.SharpSmoothLocalRates

/-! # Stability of the sharp local estimates under time translations -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology
namespace FengWangKac.Sharp

variable {n k : ℕ} {t T K B : ℝ} {F G X Y : Configuration n → ℝ}
variable {a : InitialBounds} {u : ℝ → Velocity → ℝ} {δ : ℕ → ℝ} {D : Prop}
  {P : ℝ → Configuration n → ℝ} {Q : ℕ → ℝ → Configuration n → ℝ}

theorem slice_radial (h : LocalLandauInputs a u D) (ht : 0 ≤ t) (n : ℕ) :
    RadialInput (tensorDensity (N := n) (u t)) := by
  obtain ⟨l,hl,L,hL,_,_,hp,_⟩ := h.profile (t+1) (by linarith)
  exact radialInput_density hl hL (hp t ht (by linarith)) (h.continuous t ht) n

theorem slice_pair (h : LocalLandauInputs a u D) (hn : 0 < n)
    (hP : IsWeakKacSolution P) (h₀ : P 0 =ᵐ[volume] tensorDensity (u 0))
    (ht : 0 ≤ t) (hk : k ≤ n) :
    EntropyPair (marginalDensity hk (P t)) (tensorDensity (u t)) := by
  obtain ⟨l,hl,L,hL,_,_,hp,_⟩ := h.profile (t+1) (by linarith)
  have he := transfer_law hl hL hn (hp 0 le_rfl (by linarith)) (h.continuous 0 le_rfl)
    (hp t ht (by linarith)) (h.continuous t ht) hP h₀ ht
  exact he.pair.marginal (h.positiveDensity t ht) hk

theorem slice_marginal_convergence (h : LocalLandauInputs a u D) (hn : 0 < n)
    (hP : IsWeakKacSolution P) (h₀ : P 0 =ᵐ[volume] tensorDensity (u 0))
    (hd : ∀ i, 0 ≤ δ i) (hd' : Tendsto δ atTop (𝓝 0))
    (hQ : ∀ i, IsWeakKacSolution (Q i)) (hq : ∀ i, Q i 0 = tensorDensity (u (δ i)))
    (ht : 0 ≤ t) (hk : k ≤ n) :
    Tendsto (fun i => ∫ x, |marginalDensity hk (Q i t) x - marginalDensity hk (P t) x|)
      atTop (𝓝 0) := by
  refine squeeze_zero (fun i => integral_nonneg fun _ => abs_nonneg _) (fun i => ?_)
    (tensor_slice_l1 h hd hd' n)
  have h₁ := WeakTransport.of_solution (hQ i) (slice_radial h (hd i) n)
    (EventuallyEq.of_eq (hq i)) t
  have h₂ := WeakTransport.of_solution hP (slice_radial h le_rfl n) h₀ t
  exact (marginal_l1 ((hQ i).integrable ht) (hP.integrable ht) hk).trans (h₁.l1 h₂ hn ht)

theorem slice_rates_limit (h : LocalLandauInputs a u D) (hn : 0 < n) (hT : 0 ≤ T)
    (hP : IsWeakKacSolution P) (h₀ : P 0 =ᵐ[volume] tensorDensity (u 0))
    (hd : ∀ i, 0 ≤ δ i) (hd' : Tendsto δ atTop (𝓝 0))
    (hQ : ∀ i, IsWeakKacSolution (Q i)) (hq : ∀ i, Q i 0 = tensorDensity (u (δ i)))
    (hr : ∀ i, LocalRates B T (Q i) (fun t => u (t+δ i))) : LocalRates B T P u := by
  have hp (t) (ht : t ∈ Icc 0 T) : LocalRate B (P t) (u t) := by
    have hw {k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
        totalEntropy (marginalDensity hkn (P t)) (tensorDensity (u t)) ≤ B * ((k:ℝ)/n)^2 :=
      entropy_limit_bound (slice_pair h hn hP h₀ ht.1 hkn)
        (fun i => ((hr i).pointwise t ht).pair hk hkn)
        (slice_marginal_convergence h hn hP h₀ hd hd' hQ hq ht.1 hkn)
        (tensor_slice_tendsto h ht.1 hd hd')
        (fun i => ((hr i).pointwise t ht).entropy hk hkn)
    exact ⟨fun _ => slice_pair h hn hP h₀ ht.1,fun hk hkn => hw hk hkn,
      fun hk hkn => local_pinsker (slice_pair h hn hP h₀ ht.1 hkn) hk (hw hk hkn)⟩
  refine ⟨hp,?_,?_⟩
  · intro k hk hkn
    refine csSup_le ((nonempty_Icc.mpr hT).image _) ?_
    rintro _ ⟨t,ht,rfl⟩
    exact (hp t ht).entropy hk hkn
  · intro k hk hkn
    refine csSup_le ((nonempty_Icc.mpr hT).image _) ?_
    rintro _ ⟨t,ht,rfl⟩
    exact (hp t ht).distance hk hkn

end FengWangKac.Sharp
