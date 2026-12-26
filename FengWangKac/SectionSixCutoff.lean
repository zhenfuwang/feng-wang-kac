import FengWangKac.SectionSixComparison

/-!
# The two time ranges at the end of Section 6

Use the finite-time prefactor to fix the switching time and the
four-parameter estimate of Lemma 6.2 to control the entire second
interval. Both suprema come with explicit upper bounds on the sets
of values. The construction includes the case of one particle.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac.SectionSix

def cutoffTime (K : ℝ) (n : ℕ) : ℝ := √(log n) / (2 * K)

/-- Exact intermediate expressions in the two comparisons. -/
structure CutoffBounds (K C c D d : ℝ) (n : ℕ) (H : ℝ → ℝ) : Prop where
  finite : ∀ t, 0 ≤ t → H t ≤ K / n * exp (K * t * √(log n))
  comparison : ∀ s t, 0 ≤ s → s ≤ t → H t ≤ C * H s + C * exp (-c * s ^ (2 / 5 : ℝ))
  short_bounded : BddAbove (H '' Icc 0 (cutoffTime K n))
  long_bounded : BddAbove (H '' Ici (cutoffTime K n))
  short : sSup (H '' Icc 0 (cutoffTime K n)) ≤
    K / n * exp (K * cutoffTime K n * √(log n))
  exact_value : K / n * exp (K * cutoffTime K n * √(log n)) = K / √(n : ℝ)
  long : sSup (H '' Ici (cutoffTime K n)) ≤
    C * H (cutoffTime K n) + C * exp (-c * cutoffTime K n ^ (2 / 5 : ℝ))
  decay : C * H (cutoffTime K n) + C * exp (-c * cutoffTime K n ^ (2 / 5 : ℝ)) ≤
    D * exp (-d * (log n) ^ (1 / 5 : ℝ))

variable {K C c D d : ℝ} {n : ℕ} {H : ℝ → ℝ}

theorem CutoffBounds.short_rate (h : CutoffBounds K C c D d n H) :
    sSup (H '' Icc 0 (cutoffTime K n)) ≤ K / √(n : ℝ) := h.short.trans_eq h.exact_value

theorem CutoffBounds.long_rate (h : CutoffBounds K C c D d n H) :
    sSup (H '' Ici (cutoffTime K n)) ≤ D * exp (-d * (log n) ^ (1 / 5 : ℝ)) :=
  h.long.trans h.decay

private theorem combine (hK : 0 < K) (hC : 0 < C) (hc : 0 < c) :
    ∃ D > (0:ℝ), ∃ d > (0:ℝ), ∀ {n : ℕ}, 0 < n → ∀ H : ℝ → ℝ,
      (∀ t, 0 ≤ t → H t ≤ K / n * exp (K * t * √(log n))) →
      (∀ s t, 0 ≤ s → s ≤ t → H t ≤ C * H s + C * exp (-c * s ^ (2 / 5 : ℝ))) →
      CutoffBounds K C c D d n H := by
  let d := min (1 / 2) (c / (2 * K) ^ (2 / 5 : ℝ))
  refine ⟨C * (K * exp (1/2)) + C, by positivity, d, by unfold d; positivity, ?_⟩
  intro n hn H hf hc₀
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n:ℝ) := by positivity
  have hx := Real.log_nonneg hn'
  let s := cutoffTime K n
  have hs : 0 ≤ s := by unfold s cutoffTime; positivity
  have hshort : K / n * exp (K * s * √(log n)) ∈ upperBounds (H '' Icc 0 s) := by
    rintro _ ⟨t,⟨ht,hts⟩,rfl⟩
    exact (hf t ht).trans (by gcongr)
  have hlong : C * H s + C * exp (-c * s ^ (2 / 5 : ℝ)) ∈ upperBounds (H '' Ici s) := by
    rintro _ ⟨t,ht,rfl⟩
    exact hc₀ s t hs ht
  refine ⟨hf,hc₀,⟨_,hshort⟩,⟨_,hlong⟩,
    csSup_le ((nonempty_Icc.mpr hs).image H) hshort,?_,
    csSup_le (nonempty_Ici.image H) hlong,?_⟩
  · rw [show K * cutoffTime K n * √(log n) = log n / 2 by
      unfold cutoffTime
      calc
        _ = (√(log n)) ^ 2 / 2 := by field_simp
        _ = _ := by rw [Real.sq_sqrt hx], Real.exp_half,Real.exp_log hn₀]
    have hroot := Real.sqrt_pos.mpr hn₀
    field_simp
    rw [Real.sq_sqrt hn₀.le]
  let E := exp (-d * (log n) ^ (1 / 5 : ℝ))
  have h₁ : H s ≤ K * exp (1/2) * E := by
    refine ((hf s hs).trans (finiteTimeRateBeforeCutoff hK hn' le_rfl)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hK.le
    unfold E
    rw [← Real.exp_add,Real.exp_le_exp]
    have hroot : (log n) ^ (1 / 5 : ℝ) ≤ log n + 1 := by
      rcases le_total (log n) 1 with h | h
      · exact (Real.rpow_le_one hx h (by norm_num : (0:ℝ) ≤ 1 / 5)).trans (by linarith)
      · exact (Real.rpow_le_self_of_one_le h (by norm_num : (1 / 5:ℝ) ≤ 1)).trans (by linarith)
    have h := mul_le_mul_of_nonneg_right (show d ≤ 1/2 from min_le_left _ _)
      (Real.rpow_nonneg hx (1/5 : ℝ))
    linarith
  have h₂ : exp (-c * s ^ (2 / 5 : ℝ)) ≤ E := by
    unfold E s cutoffTime
    rw [Real.exp_le_exp,Real.div_rpow (Real.sqrt_nonneg _) (by positivity),
      Real.sqrt_eq_rpow,← Real.rpow_mul hx,show (1/2:ℝ)*(2/5) = 1/5 by norm_num]
    have h := mul_le_mul_of_nonneg_right (show d ≤ c / (2*K) ^ (2 / 5 : ℝ) from
      min_le_right _ _) (Real.rpow_nonneg hx (1/5:ℝ))
    convert neg_le_neg h using 1 <;> ring
  exact (add_le_add (mul_le_mul_of_nonneg_left h₁ hC.le)
    (mul_le_mul_of_nonneg_left h₂ hC.le)).trans_eq (by unfold E; ring)

/-- The two estimates in the proof of Theorem 1.5, for every particle
solution with the prescribed initial law. The constants of Lemma 6.2
are chosen before the initial Hessian bound. -/
theorem cutoff {L J : ℝ} (H I : ℝ) (hL : 0 < L) (hJ : 0 < J) :
    ∃ C > (0:ℝ), ∃ c > (0:ℝ), ∀ {a : InitialBounds},
      a.H₀ = H → a.I₀ = I → a.L₀ = L → a.L₁ = J →
      ∃ K > (0:ℝ), ∃ D > (0:ℝ), ∃ d > (0:ℝ), ∀ {n : ℕ}, 0 < n → ∀ u F,
      InitialDensity a (u 0) → IsLandauSolution u →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      (∀ t, 0 < t → (∫ v, u t v) = 1) → LocallyBoundedFisher u →
      IsWeakKacSolution (N := n) F → F 0 =ᵐ[volume] tensorDensity (u 0) →
      CutoffBounds K C c D d n (fun t => normalizedEntropy (F t) (tensorDensity (u t))) := by
  obtain ⟨_,_,_,_,_,_,_,_,C,hC,c,hc,hcmp⟩ := comparison H I hL hJ
  refine ⟨C,hC,c,hc,?_⟩
  intro a hH hI h₀ h₁
  obtain ⟨K,hK,_,_,_,_,hr⟩ := weak_particle_rates_of_mass_fisher a
  obtain ⟨D,hD,d,hd,hb⟩ := combine hK hC hc
  refine ⟨K,hK,D,hD,d,hd,?_⟩
  intro n hn u F hi hu hs hm hF hw hinit
  obtain ⟨σ,h⟩ := hu.exists_frame
  have hfin := (hr hn u σ F hi h hs hm hF hw hinit).finite
  have hcomp := (hcmp hH hI h₀ h₁ u hi hu hs hm hF).2 hn F hw hinit
  exact hb hn _ (fun t ht => (hfin t ht).1) hcomp.time

end FengWangKac.SectionSix
