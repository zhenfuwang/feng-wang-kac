import FengWangKac.SharpPowerMultiplier

/-!
# Pairwise limit of the power-test flux

The bound uses only an upper bound on the test, an L² bound on the
pairwise derivative of the test, common density and Fisher bounds and
the separation of velocities on a compact neighborhood of its support.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff InnerProductSpace

namespace FengWangKac.Sharp.PowerLocal
open KacPairLimit

variable {N : ℕ} {K L : Set (Configuration N)} {i j : Fin N}
  {C c D d B R S : ℝ}

/-- Spatial limit of the tested pair contribution. Both the absolute
integral bound and L¹ convergence hold on the full configuration space. -/
theorem pair_limit (hC : 0 < C) (hc : 0 < c) (hD : 0 < D) (hd : 0 < d)
    (hB : 0 < B) (hR : 0 ≤ R) (hS : 0 ≤ S) (hK : IsCompact K)
    (hL : IsCompact L) (hkl : K ⊆ L) (hs : ∀ W ∈ L, Function.Injective W) (hij : i ≠ j) :
    ∃ H > (0 : ℝ), ∀ (χ : Configuration N → ℝ) (q : ℝ),
      ContDiff ℝ ∞ χ → tsupport χ ⊆ K → (∀ V, ‖χ V‖ ≤ R) →
      (∫ V, ‖cutoffField χ i j V‖ ^ 2) ≤ S → q ∈ Icc 0 1 →
      ∀ (F : Configuration N → ℝ) (A : Configuration N → Configuration N),
      Integrable F → HasWeakScore F A →
      (∀ᵐ W ∂volume, d * exp (-D * energy W) ≤ F W ∧ F W ≤ C * exp (-c * energy W)) →
      (∀ k, Integrable (fun V => ‖A V k‖ ^ 2 * F V) ∧ (∫ V, ‖A V k‖ ^ 2 * F V) ≤ B) →
      ParticleIntegralLimit
        (fun n V => ⟪particleGradient (test χ q n F) i V -
          particleGradient (test χ q n F) j V,
          particleMollify n (localPairFlux L F A i j) V⟫_ℝ)
        (pair χ q F A i j) H := by
  obtain ⟨a,ha,hb⟩ := particleMollify_compact_bounds hC hc hD hd hK
  obtain ⟨Y,hY',hy⟩ := multiplier_bounds ha C
  obtain ⟨T,ht,hT⟩ := separation hL hs hij
  let P := 4 * C * B
  let Q := T ^ 2 * P
  let X := R * Y
  have hX : 0 ≤ X := by unfold X; positivity
  have hY : 0 ≤ Y := hY'.le
  have hP : 0 ≤ P := by unfold P; positivity
  have hQ : 0 ≤ Q := by unfold Q; positivity
  refine ⟨X * (P + Q) + Y * (S + Q) + 1,by positivity,?_⟩
  intro χ q hχ hk hχb hχs hq F A hi ha' hf hw
  have hk' : HasCompactSupport χ := hK.of_isClosed_subset (isClosed_tsupport _) hk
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
  obtain ⟨hI,hJ⟩ := multipliers hY hy hq hR hK hχ.continuous hk hχb hi hp (hb F hi hf)
  have hu₁ := particleMollify_inner_mul h₁ h₂ hX hI.measurable hI.bound hI.limit
  have hu₂ := particleMollify_inner_mul_right h₃ h₂ hY hJ.measurable hJ.bound hJ.limit
  have he := (hu₁.add hu₂).mono ((add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add h₁' h₂') hX)
    (mul_le_mul_of_nonneg_left (add_le_add hχs h₂') hY)).trans
    (le_add_of_nonneg_right zero_le_one))
  have he₁ (n : ℕ) (V : Configuration N) :=
    mollified_pair (q := q) hχ hk ha' hi n i j V (hp' n V) (particleMollify n (localPairFlux L F A i j) V)
  rw [funext (limit_pair (q := q) hk hkl F A i j)]
  simp_rw [he₁]
  exact he

end FengWangKac.Sharp.PowerLocal
