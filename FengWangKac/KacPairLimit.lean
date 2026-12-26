import FengWangKac.KacPairLimitIdentity
import FengWangKac.KacPairLimitAdd

/-!
# Spatial convergence of the localized entropy production

A common Gaussian envelope and a uniform Fisher bound suffice for
the limit of every pair contribution. The absolute integrals are
bounded by a constant fixed before choosing the density, the weak
score, or the mollification scale. This allows integration in time.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff InnerProductSpace

namespace FengWangKac

open KacPairLimit

variable {N : ℕ} {K L : Set (Configuration N)} {i j : Fin N}
  {χ : Configuration N → ℝ} {C c D d B : ℝ}

/-- Spatial limit of the tested pair contribution. Both the absolute
integral bound and L¹ convergence hold on the full configuration space. -/
theorem localEntropyPair_limit (hC : 0 < C) (hc : 0 < c) (hD : 0 < D) (hd : 0 < d)
    (hB : 0 < B) (hχ : ContDiff ℝ ∞ χ) (hK : IsCompact K) (hk : tsupport χ ⊆ K)
    (hL : IsCompact L) (hkl : K ⊆ L) (hs : ∀ W ∈ L, Function.Injective W) (hij : i ≠ j) :
    ∃ H > (0 : ℝ), ∀ (F : Configuration N → ℝ) (A : Configuration N → Configuration N),
      Integrable F → HasWeakScore F A →
      (∀ᵐ W ∂volume, d * exp (-D * energy W) ≤ F W ∧ F W ≤ C * exp (-c * energy W)) →
      (∀ k, Integrable (fun V => ‖A V k‖ ^ 2 * F V) ∧ (∫ V, ‖A V k‖ ^ 2 * F V) ≤ B) →
      ParticleIntegralLimit
        (fun n V => ⟪particleGradient (localEntropyTest χ n F) i V -
          particleGradient (localEntropyTest χ n F) j V,
          particleMollify n (localPairFlux L F A i j) V⟫_ℝ)
        (localEntropyPair χ F A i j) H := by
  obtain ⟨a,ha,hb⟩ := particleMollify_compact_bounds hC hc hD hd hK
  have hk' : HasCompactSupport χ := hK.of_isClosed_subset (isClosed_tsupport _) hk
  obtain ⟨R,hR⟩ := hk'.exists_bound_of_continuous hχ.continuous
  have hR' := (norm_nonneg _).trans (hR 0)
  obtain ⟨T,ht,hT⟩ := separation hL hs hij
  let G := cutoffField χ i j
  let G₂ := ∫ V, ‖G V‖ ^ 2
  let P := 4 * C * B
  let Q := T ^ 2 * P
  let X := R * a⁻¹
  let Y := |log a| + |log C| + 1
  have hX : 0 ≤ X := by unfold X; positivity
  have hY : 0 ≤ Y := by unfold Y; positivity
  have hG₂ : 0 ≤ G₂ := integral_nonneg fun _ => sq_nonneg _
  have hP : 0 ≤ P := by unfold P; positivity
  have hQ : 0 ≤ Q := by unfold Q; positivity
  refine ⟨X * (P + Q) + Y * (G₂ + Q) + 1,by positivity,fun F A hi ha' hf hw => ?_⟩
  have hp : ∀ᵐ V ∂volume, 0 < F V := hf.mono fun _ h => (mul_pos hd (exp_pos _)).trans_le h.1
  have hu : ∀ᵐ V ∂volume, 0 ≤ F V ∧ F V ≤ C := by
    filter_upwards [hp,hf] with V hv h
    have he : 0 ≤ energy V := (Nat.cast_nonneg _).trans (energy_ge_count V)
    exact ⟨hv.le,h.2.trans (mul_le_of_le_one_right hC.le (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) he)))⟩
  have hp' (n : ℕ) (V : Configuration N) : 0 < particleMollify n F V :=
    (mul_pos hd (exp_pos _)).trans_le (particleMollify_gaussian hC hc hD hd hi hf n V).1
  obtain ⟨h₁,h₁'⟩ := score_bound hC ha' hu hw i j
  obtain ⟨h₂,h₂'⟩ := flux_bound hL hs hij ha' ht hT h₁ h₁'
  have h₃ := cutoff_mem hχ hk' i j
  have hI := inverse_multiplier ha hR' hχ.continuous hk hR hi hp (hb F hi hf)
  have hJ := log_multiplier ha hK hi hp (hb F hi hf)
  have hu₁ := particleMollify_inner_mul h₁ h₂ hX hI.measurable hI.bound hI.limit
  have hu₂ := particleMollify_inner_mul_right h₃ h₂ hY hJ.measurable hJ.bound hJ.limit
  have he := (hu₁.add hu₂).mono ((add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add h₁' h₂') hX)
    (mul_le_mul_of_nonneg_left (add_le_add (le_refl G₂) h₂') hY)).trans
    (le_add_of_nonneg_right zero_le_one))
  have he₁ (n : ℕ) (V : Configuration N) :=
    mollified_pair hχ hk ha' hi n i j V (hp' n V) (particleMollify n (localPairFlux L F A i j) V)
  rw [funext (limit_pair hk hkl F A i j)]
  simp_rw [he₁]
  exact he

end FengWangKac
