import FengWangKac.SharpPowerPath

/-!
# Power identity before removing the mollifier
-/

noncomputable section
open MeasureTheory Real Filter Set
open scoped ContDiff Topology

namespace FengWangKac.Sharp.PowerLocal

variable {N n : ℕ} {F G w : ℝ → Configuration N → ℝ}
  {U : ℝ → Configuration N → Configuration N} {T M : ℝ}
  {K L : Set (Configuration N)} {χ : Configuration N → ℝ} {p v : ℝ → ℝ}

theorem mollified (hF : IsWeakKacSolution F) (hG : PowerReference G U w T)
    (hp : Path p v T) (hχ : Continuous χ) (hk : Function.support χ ⊆ K)
    (hK : IsCompact K) (hL : IsCompact L) (hd : ∀ W ∈ L, Function.Injective W)
    (hs : ∀ V ∈ K, ∀ W, ‖V - W‖ ≤ 1 / ((n : ℝ) + 1) → W ∈ L)
    (hf : Bounds K χ F G w p v T M) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun s => derivative K χ n (F s) (G s) (w s) (p s) (v s)) volume 0 t ∧
    (∫ s in (0:ℝ)..t, derivative K χ n (F s) (G s) (w s) (p s) (v s)) =
      spatial K χ (particleMollify n (F t)) (G t) (p t) -
        spatial K χ (particleMollify n (F 0)) (G 0) (p 0) := by
  obtain ⟨B,hB,hb⟩ := KacBump.rate_on_compact hK hL hd hs
  let P := fun s => particleMollify n (F s)
  let D := fun s => particleMollifiedRate n (F s)
  let X := fun s V => moment (χ V) (P s V) (G s V) (p s)
  let Y₁ := fun s V => coefficient (χ V) (P s V) (G s V) (p s) * D s V
  let Y₂ := fun s V => source (χ V) (P s V) (G s V) (p s) (v s) (w s V)
  let Y := fun s V => Y₁ s V + Y₂ s V
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hsub' : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
  have hx (s) (h : s ∈ Icc 0 T) : ContinuousOn (P s) K :=
    (particleMollify_smooth (hF.integrable h.1).locallyIntegrable n).continuous.continuousOn
  have hy (s) (h : s ∈ Icc 0 T) : ContinuousOn (D s) K ∧ ∀ V ∈ K, ‖D s V‖ ≤ B :=
    hb _ (hF.integrable h.1) (hF.nonneg s h.1) (hF.mass s h.1)
  have h₁ (s) (h : s ∈ Icc 0 T) : ContinuousOn (Y₁ s) K :=
    (coefficient_cont hχ.continuousOn (hx s h) (hG.space s h).continuousOn
      continuousOn_const (hf.lower s h n) (fun V _ => hG.pos s h V)).mul (hy s h).1
  have h₂ (s) (h : s ∈ Ioc 0 T) : ContinuousOn (Y₂ s) K := by
    have h' := Ioc_subset_Icc_self h
    exact source_cont hχ.continuousOn (hx s h') (hG.space s h').continuousOn
      continuousOn_const continuousOn_const (hG.rate s h).continuousOn
      (hf.lower s h' n) (fun V _ => hG.pos s h' V)
  have he : (fun s => ∫ V in K, Y s V) =ᵐ[volume.restrict (uIoc 0 t)]
      fun s => derivative K χ n (F s) (G s) (w s) (p s) (v s) := by
    rw [uIoc_of_le ht.1]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s h
    have h' := hsub' h
    unfold Y derivative costRate
    rw [neg_neg, integral_add ((h₁ s (Ioc_subset_Icc_self h')).integrableOn_compact hK)
      ((h₂ s h').integrableOn_compact hK)]
    refine congrArg (fun a => a + ∫ V in K, Y₂ s V) ?_
    refine setIntegral_eq_integral_of_forall_compl_eq_zero (f := Y₁ s) ?_
    intro V hv
    simp [Y₁,coefficient, show χ V = 0 from by_contra fun h => hv (hk h)]
  have hl : IntervalIntegrable (fun s => ∫ V in K, Y s V) volume 0 t ∧
      (∫ s in (0:ℝ)..t, ∫ V in K, Y s V) = (∫ V in K, X t V) - ∫ V in K, X 0 V := by
    refine compact_primitive (X := X) (Y := Y) (B := M) (D := M * B + M) hK ht.1
      ?_ ?_ ?_ ?_ (fun s h => hf.value _ (hsub h) n) ?_
    · intro s h
      have h' := hsub h
      exact moment_cont hχ.continuousOn (hx s h') (hG.space s h').continuousOn
        continuousOn_const (hf.lower s h' n) (fun V _ => hG.pos s h' V)
    · intro s h
      have h' := hsub' (Ioo_subset_Ioc_self h)
      exact ((h₁ s (Ioc_subset_Icc_self h')).add (h₂ s h')).aestronglyMeasurable hK.measurableSet
    · intro V hv
      exact moment_cont continuousOn_const
        (hF.continuous_particleMollify_time n V ht.1) ((hG.time V).mono hsub)
        (hp.continuousOn.mono hsub) (fun s h => hf.lower s (hsub h) n V hv)
        (fun s h => hG.pos s (hsub h) V)
    · intro V hv s h
      have h' := hsub (Ioo_subset_Icc_self h)
      have hsep : ∀ W, ‖V - W‖ ≤ 1 / ((n : ℝ) + 1) → Function.Injective W :=
        fun W hw => hd W (hs V hv W hw)
      exact moment_deriv _ (hf.lower s h' n V hv) (hG.pos s h' V)
        (hF.hasDerivAt_particleMollify_time hsep h.1)
        (hG.deriv s (hsub' (Ioo_subset_Ioc_self h)) V) (hp.deriv s h')
    · intro s h V hv
      obtain ⟨hm,hw⟩ := hf.partials s (hsub' (Ioo_subset_Ioc_self h)) n V hv
      refine (norm_add_le _ _).trans (add_le_add ?_ hw)
      unfold Y₁
      rw [norm_mul]
      exact mul_le_mul hm ((hy s (hsub (Ioo_subset_Icc_self h))).2 _ hv)
        (norm_nonneg _) hf.pos.le
  exact ⟨hl.1.congr_ae he,(intervalIntegral.integral_congr_ae_restrict he.symm).trans hl.2⟩

end FengWangKac.Sharp.PowerLocal
