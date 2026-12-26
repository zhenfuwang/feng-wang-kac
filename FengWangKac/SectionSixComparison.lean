import FengWangKac.SectionSixEquilibrium
import FengWangKac.KacEnvelopeDrop

/-!
# Two-time estimates for arbitrary weak solutions with product data

The equilibrium comparison uses the conserved distribution of energy
and entropy contraction. The initial equality is only needed almost
everywhere. The two changes of reference and the resulting estimates
of Lemmas 6.1 and 6.2 all use the same Rényi increment.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac

variable {n : ℕ} {F : ℝ → Configuration n → ℝ} {f : Velocity → ℝ}
  {a : InitialBounds} {u : ℝ → Velocity → ℝ} {A d r B L J : ℝ}

/-- The contraction at the start of Section 6, including finiteness of
the relative entropy at both endpoints. -/
theorem IsWeakKacSolution.product_maxwellian_contraction (hF : IsWeakKacSolution F)
    (hn : 0 < n) (hi : InitialDensity a f) (h₀ : F 0 =ᵐ[volume] tensorDensity f) :
    (∀ t, 0 ≤ t → EntropyPair (F t) (tensorDensity maxwellian)) ∧
    AntitoneOn (fun t => normalizedEntropy (F t) (tensorDensity maxwellian)) (Ici 0) := by
  have hw := hF.product_envelope hn hi h₀
  have he : Integrable (fun V => energy V * F 0 V) := by
    obtain ⟨G,hG,hinit,_⟩ := hi.exists_unique_weak_kac hn
    refine (hG.integrable_energy_of_gaussian hinit hi.pos hi.mass
      (ae_of_all _ hi.gaussian) le_rfl).congr ?_
    filter_upwards [h₀] with V hv
    rw [hinit,hv]
  have hd := (hw.entropy_contraction hn hF he).decay (hw.integrable_entropy hF he)
  refine ⟨fun t ht => ⟨hF.nonneg t ht,ae_of_all _ (tensorDensity_pos maxwellian_pos),
    hF.mass t ht,tensorDensity_mass_one integral_maxwellian,(hd.maxwellian hF he ht).1⟩,?_⟩
  intro s hs t _ hst
  exact (hd.contracts hF he s t hs hst (hd.maxwellian hF he hs).1).2

namespace SectionSix

/-- The radius-dependent inequality and its Grönwall estimate follow
from the same constants as the equilibrium bound. -/
theorem EquilibriumBounds.dissipation (h : EquilibriumBounds A d r B u)
    (t : ℝ) (ht : 0 < t) (R : ℝ) (hR : 0 < R) :
    d / R ^ 3 * (velocityEntropy (u t) maxwellian - A * exp (-d * R ^ 2)) ≤
      landauEntropyDissipation (u t) := by
  have he := h.relaxation.decay t ht R hR
  rw [(h.identity t ht).2.deriv,neg_mul,neg_le_neg_iff] at he
  exact he

theorem EquilibriumBounds.two_scale (h : EquilibriumBounds A d r B u) (hA : 0 ≤ A)
    (t : ℝ) (ht : 0 ≤ t) (R : ℝ) (hR : 0 < R) :
    velocityEntropy (u t) maxwellian ≤ A * exp (-d * (t / R ^ 3)) + A * exp (-d * R ^ 2) :=
  h.relaxation.two_scale hA t ht R hR

/-- The two changes of reference, with the equilibrium contraction,
the Rényi comparison and the explicit time comparison. -/
structure ParticleComparison (r C c : ℝ) (u : ℝ → Velocity → ℝ)
    (F : ℝ → Configuration n → ℝ) : Prop where
  finite : ∀ t, 0 ≤ t → EntropyPair (F t) (tensorDensity (u t))
  stationary : ∀ t, 0 ≤ t → EntropyPair (F t) (tensorDensity maxwellian)
  contraction : AntitoneOn (fun t => normalizedEntropy (F t) (tensorDensity maxwellian)) (Ici 0)
  forward : ∀ s, 0 ≤ s → normalizedEntropy (F s) (tensorDensity maxwellian) ≤
    (1 + 1/r) * normalizedEntropy (F s) (tensorDensity (u s)) + renyiDivergence r (u s) maxwellian
  reverse : ∀ t, 0 ≤ t → normalizedEntropy (F t) (tensorDensity (u t)) ≤
    (1 + 1/r) * normalizedEntropy (F t) (tensorDensity maxwellian) + renyiDivergence r maxwellian (u t)
  renyi : ∀ s t, 0 ≤ s → s ≤ t →
    normalizedEntropy (F t) (tensorDensity (u t)) ≤
      (1 + 1/r) * (1 + 1/r) * normalizedEntropy (F s) (tensorDensity (u s)) +
        (1 + 1/r) * renyiDivergence r (u s) maxwellian + renyiDivergence r maxwellian (u t)
  time : ∀ s t, 0 ≤ s → s ≤ t →
    normalizedEntropy (F t) (tensorDensity (u t)) ≤
      C * normalizedEntropy (F s) (tensorDensity (u s)) + C * exp (-c * s ^ (2 / 5 : ℝ))

/-- Both lemmas of Section 6. All constants are independent of the initial
Hessian bound, both solutions, the times and the particle count. -/
theorem comparison (H I : ℝ) (hL : 0 < L) (hJ : 0 < J) :
    ∃ A > (0:ℝ), ∃ d > (0:ℝ), ∃ r > (0:ℝ), ∃ B > (0:ℝ), ∃ C > (0:ℝ), ∃ c > (0:ℝ),
      ∀ {a : InitialBounds}, a.H₀ = H → a.I₀ = I → a.L₀ = L → a.L₁ = J →
      ∀ u, InitialDensity a (u 0) → IsLandauSolution u →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      (∀ t, 0 < t → (∫ v, u t v) = 1) → LocallyBoundedFisher u →
      EquilibriumBounds A d r B u ∧ ∀ {n : ℕ}, 0 < n → ∀ F, IsWeakKacSolution (N := n) F →
        F 0 =ᵐ[volume] tensorDensity (u 0) → ParticleComparison r C c u F := by
  obtain ⟨A,hA,d,hd,r,hr,B,hB,he⟩ := equilibrium H I hL hJ
  let b := 1 + 1/r
  have hb : 0 < b := by unfold b; positivity
  have hD : 0 ≤ divergenceConstant A B := by unfold divergenceConstant distanceConstant; positivity
  refine ⟨A,hA,d,hd,r,hr,B,hB,max (b*b) ((b+1) * divergenceConstant A B),
    (mul_pos hb hb).trans_le (le_max_left _ _),d/4,by positivity,?_⟩
  intro a hH hI h₀ h₁ u hi hu hs hm hF
  have h := he hH hI h₀ h₁ u hi hu hs hm hF
  refine ⟨h,?_⟩
  intro n hn F hw hinit
  obtain ⟨hM,hc⟩ := hw.product_maxwellian_contraction hn hi hinit
  have hm' : PositiveDensity maxwellian := ⟨maxwellian_pos,integral_maxwellian⟩
  have rev (t) (ht : 0 ≤ t) := entropy_change_of_reference hn hr hm' (h.positive t ht)
    (h.integrable t ht).2 (hM t ht)
  have fwd (t) (ht : 0 ≤ t) := (entropy_change_of_reference hn hr (h.positive t ht) hm'
    (h.integrable t ht).1 (rev t ht).1).2
  refine ⟨fun t ht => (rev t ht).1,hM,hc,fwd,fun t ht => (rev t ht).2,?_,?_⟩
  · intro s t hₛ hst
    have ht := hₛ.trans hst
    exact renyi_entropy_comparison hn hr hr (h.positive s hₛ) (h.positive t ht) hm'
      (h.integrable s hₛ).1 (h.integrable t ht).2 (rev s hₛ).1 (hM t ht) (hc hₛ ht hst)
  · exact entropyComparisonOfRenyiDecay
      (H := fun t => normalizedEntropy (F t) (tensorDensity (u t)))
      (M := fun t => normalizedEntropy (F t) (tensorDensity maxwellian))
      (P := fun t => renyiDivergence r (u t) maxwellian)
      (Q := fun t => renyiDivergence r maxwellian (u t))
      (B := b) hb.le hD (by positivity : 0 ≤ d/4)
      (fun t ht => (rev t ht).1.entropy_nonneg)
      (fun t ht => renyiDivergence_nonneg hr (h.positive t ht) hm' (h.integrable t ht).1)
      (fun t ht => renyiDivergence_nonneg hr hm' (h.positive t ht) (h.integrable t ht).2)
      fwd (fun t ht => (rev t ht).2) (fun _ _ hs hst => hc hs (hs.trans hst) hst) h.decay

end SectionSix
end FengWangKac
