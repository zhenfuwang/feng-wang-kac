import FengWangKac.Conservation
import FengWangKac.SuperadditivityMarginals

/-!
# Propagation of exchangeability by the Kac equation

A permutation relabels the particle gradients and the pair fluxes. The
difference of the two divergences is symmetric in the labels. Rewriting
the generator as a sum over all ordered pairs therefore makes it commute
with relabeling. For exchangeable initial data, uniqueness then identifies
the relabeled solution with the original one.
-/

noncomputable section

open MeasureTheory Finset
open scoped ContDiff InnerProductSpace

namespace FengWangKac

variable {N : ℕ}

/-- Pull a velocity configuration back by a permutation of its particle labels. -/
def relabel (σ : Equiv.Perm (Fin N)) : Configuration N ≃ᵐ Configuration N :=
  MeasurableEquiv.arrowCongr' σ.symm (MeasurableEquiv.refl Velocity)

theorem relabel_apply (σ : Equiv.Perm (Fin N)) (V : Configuration N) :
    relabel σ V = V ∘ σ := rfl

theorem relabel_symm (σ : Equiv.Perm (Fin N)) (V : Configuration N) :
    relabel σ.symm (relabel σ V) = V := by
  funext i
  simp only [relabel_apply, Function.comp_apply, Equiv.apply_symm_apply]

theorem relabel_measurePreserving (σ : Equiv.Perm (Fin N)) :
    MeasurePreserving (relabel σ) :=
  volume_preserving_arrowCongr' σ.symm (MeasurableEquiv.refl Velocity)
    (MeasurePreserving.id volume)

theorem relabel_contDiff (σ : Equiv.Perm (Fin N)) : ContDiff ℝ ∞ (relabel σ) :=
  contDiff_pi.mpr fun i => contDiff_apply ℝ Velocity (σ i)

theorem relabel_compact {φ : Configuration N → ℝ} (hc : HasCompactSupport φ)
    (σ : Equiv.Perm (Fin N)) : HasCompactSupport (φ ∘ relabel σ) := by
  have hk : IsCompact (tsupport φ) := hc
  refine HasCompactSupport.of_support_subset_isCompact
    (hk.image (relabel_contDiff σ.symm).continuous) ?_
  intro V hV
  exact ⟨relabel σ V, subset_tsupport φ hV, relabel_symm σ V⟩

theorem particleGradient_relabel (φ : Configuration N → ℝ)
    (σ : Equiv.Perm (Fin N)) (i : Fin N) (V : Configuration N) :
    particleGradient (φ ∘ relabel σ) (σ i) V = particleGradient φ i (relabel σ V) := by
  have hu (v : Velocity) :
      relabel σ (Function.update V (σ i) v) = Function.update (relabel σ V) i v := by
    funext j
    by_cases h : j = i
    · subst j
      simp [relabel_apply]
    · simp only [relabel_apply, Function.comp_apply, Function.update_of_ne h,
        Function.update_of_ne (σ.injective.ne h)]
  simp only [particleGradient, Function.comp_apply, hu]
  rfl

theorem particleDivergence_relabel (X : Configuration N → Velocity)
    (σ : Equiv.Perm (Fin N)) (i : Fin N) (V : Configuration N) :
    particleDivergence (X ∘ relabel σ) (σ i) V =
      particleDivergence X i (relabel σ V) := by
  refine sum_congr rfl fun k _ => ?_
  exact congrArg (fun v : Velocity => v k)
    (particleGradient_relabel (fun W => X W k) σ i V)

theorem kacPairFlux_relabel (φ : Configuration N → ℝ) (σ : Equiv.Perm (Fin N))
    (i j : Fin N) :
    kacPairFlux (φ ∘ relabel σ) (σ i) (σ j) = kacPairFlux φ i j ∘ relabel σ := by
  funext V
  rw [kacPairFlux, particleGradient_relabel, particleGradient_relabel]
  rfl

theorem kacPairFlux_swap (φ : Configuration N → ℝ) (i j : Fin N) :
    kacPairFlux φ j i = -kacPairFlux φ i j := by
  funext V
  rw [Pi.neg_apply, kacPairFlux, kacPairFlux, ← neg_sub (V i),
    ← neg_sub (particleGradient φ i V)]
  simp only [coulomb, smul_neg, inner_neg_left, inner_neg_right, norm_neg, neg_neg]
  module

private theorem divergence_neg (X : Configuration N → Velocity)
    (i : Fin N) (V : Configuration N) :
    particleDivergence (-X) i V = -particleDivergence X i V := by
  simp [particleDivergence, particleGradient, gradient, sum_neg_distrib]

/-- One pair's contribution to the generator before normalization. -/
def pairGenerator (φ : Configuration N → ℝ) (V : Configuration N) (i j : Fin N) : ℝ :=
  particleDivergence (kacPairFlux φ i j) i V - particleDivergence (kacPairFlux φ i j) j V

theorem pairGenerator_comm (φ : Configuration N → ℝ) (V : Configuration N) (i j : Fin N) :
    pairGenerator φ V j i = pairGenerator φ V i j := by
  rw [pairGenerator, pairGenerator, kacPairFlux_swap φ i j, divergence_neg, divergence_neg]
  ring

theorem kacGenerator_ordered (φ : Configuration N → ℝ) (V : Configuration N) :
    kacGenerator φ V = (∑ i, ∑ j, pairGenerator φ V i j) / (2 * N) := by
  let g (i j : Fin N) := if i < j then pairGenerator φ V i j else 0
  have hs (i j : Fin N) : pairGenerator φ V i j = g i j + g j i := by
    rcases lt_trichotomy i j with h | h | h
    · simp [g, h, not_lt.mpr h.le]
    · subst j
      simp [g, pairGenerator]
    · simp [g, h, not_lt.mpr h.le, pairGenerator_comm φ V i j]
  have hswap : (∑ i, ∑ j, g j i) = ∑ i, ∑ j, g i j := sum_comm
  have he : (∑ i, ∑ j, pairGenerator φ V i j) = 2 * (∑ i, ∑ j, g i j) := by
    simp only [hs, sum_add_distrib, hswap, two_mul]
  rw [he, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  simp only [kacGenerator, ← filter_lt_eq_Ioi, sum_filter, g, pairGenerator]

/-- The master equation treats all labels symmetrically. -/
theorem kacGenerator_relabel (φ : Configuration N → ℝ)
    (σ : Equiv.Perm (Fin N)) (V : Configuration N) :
    kacGenerator (φ ∘ relabel σ) V = kacGenerator φ (relabel σ V) := by
  rw [kacGenerator_ordered, kacGenerator_ordered]
  refine congrArg (fun x : ℝ => x / (2 * N)) ?_
  rw [← Equiv.sum_comp σ (fun i => ∑ j, pairGenerator (φ ∘ relabel σ) V i j)]
  refine sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp σ (pairGenerator (φ ∘ relabel σ) V (σ i))]
  refine sum_congr rfl fun j _ => ?_
  simp only [pairGenerator, kacPairFlux_relabel, particleDivergence_relabel]

namespace IsWeakKacSolution

variable {F : ℝ → Configuration N → ℝ}

/-- Relabeling gives another weak solution. Both integrability conditions
in the weak formulation are transported by the volume-preserving map. -/
theorem permute (h : IsWeakKacSolution F) (σ : Equiv.Perm (Fin N)) :
    IsWeakKacSolution (fun t => F t ∘ relabel σ) := by
  have hp := relabel_measurePreserving σ
  refine ⟨fun t ht => hp.quasiMeasurePreserving.ae (h.nonneg t ht),
    fun t ht => (hp.integral_comp' _).trans (h.mass t ht), ?_⟩
  intro φ hφ hc t ht
  let ψ := φ ∘ relabel σ.symm
  obtain ⟨hi, hi', he⟩ := h.weak ψ (hφ.comp (relabel_contDiff σ.symm))
    (relabel_compact hc σ.symm) t ht
  have hg (s : ℝ) : (fun V => kacGenerator φ V * (F s ∘ relabel σ) V) =
      (fun W => kacGenerator ψ W * F s W) ∘ relabel σ := by
    funext V
    simp only [Function.comp_apply, ψ, kacGenerator_relabel, relabel_symm]
  have hg' (s : ℝ) : (∫ V, kacGenerator φ V * (F s ∘ relabel σ) V) =
      ∫ W, kacGenerator ψ W * F s W := by
    rw [hg]
    exact hp.integral_comp' (fun W => kacGenerator ψ W * F s W)
  have hφ' (s : ℝ) : (∫ V, φ V * (F s ∘ relabel σ) V) = ∫ W, ψ W * F s W := by
    refine Eq.trans ?_ (hp.integral_comp' (fun W => ψ W * F s W))
    simp only [ψ, Function.comp_apply, relabel_symm]
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hi] with s hs
    rw [hg]
    exact (hp.integrable_comp_emb (relabel σ).measurableEmbedding).mpr hs
  · simp_rw [hg']
    exact hi'
  · simp_rw [hφ', hg']
    exact he

/-- Uniqueness is required only for the given initial law. -/
theorem exchangeable (h : IsWeakKacSolution F)
    (hu : ∀ {G : ℝ → Configuration N → ℝ}, IsWeakKacSolution G →
      F 0 =ᵐ[volume] G 0 → ∀ t, 0 ≤ t → F t =ᵐ[volume] G t)
    (hinit : ExchangeableDensity (F 0)) {t : ℝ} (ht : 0 ≤ t) :
    ExchangeableDensity (F t) := by
  intro σ
  exact (hu (h.permute σ) (hinit σ).symm t ht).symm

/-- Product initial data from Section 1.2 are exchangeable, even when only
the initial probability law, hence its density up to null sets, is specified. -/
theorem exchangeable_of_tensor_ae (h : IsWeakKacSolution F)
    (hu : ∀ {G : ℝ → Configuration N → ℝ}, IsWeakKacSolution G →
      F 0 =ᵐ[volume] G 0 → ∀ t, 0 ≤ t → F t =ᵐ[volume] G t)
    {f : Velocity → ℝ} (hinit : F 0 =ᵐ[volume] tensorDensity f) {t : ℝ} (ht : 0 ≤ t) :
    ExchangeableDensity (F t) := by
  refine h.exchangeable hu (fun σ => ?_) ht
  filter_upwards [(relabel_measurePreserving σ).quasiMeasurePreserving.ae hinit, hinit]
    with V hv hx
  exact hv.trans ((tensorDensity_permute f V σ).trans hx.symm)

/-- Specialization to the initial condition in the finite-time theorem. -/
theorem exchangeable_of_tensor (h : IsWeakKacSolution F)
    (hu : ∀ {G : ℝ → Configuration N → ℝ}, IsWeakKacSolution G →
      F 0 =ᵐ[volume] G 0 → ∀ t, 0 ≤ t → F t =ᵐ[volume] G t)
    {f : Velocity → ℝ} (hinit : F 0 = tensorDensity f) {t : ℝ} (ht : 0 ≤ t) :
    ExchangeableDensity (F t) :=
  h.exchangeable_of_tensor_ae hu (Filter.EventuallyEq.of_eq hinit) ht

end IsWeakKacSolution
end FengWangKac
