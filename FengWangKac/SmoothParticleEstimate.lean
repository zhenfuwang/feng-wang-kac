import FengWangKac.SmoothParticleIntegrability

/-!
# Integrated comparison of smooth particle dissipations

Multiplying the normalized estimate by the retained mass removes the
normalization from the cost. The remaining error depends only on the
upper bound for the density and the collision energy of the cutoff.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac.SmoothParticle

variable {N : ℕ} {u : Configuration N → ℝ} {ψ : ℝ → ℝ} {p δ U : ℝ}

theorem localized_smooth (hu : ContDiff ℝ ∞ u) (hc : ContDiff ℝ ∞ ψ) (n : ℕ) (p : ℝ) :
    ContDiff ℝ ∞ (localizedDensity (localEntropyWeight ψ n) u p) := by
  unfold localizedDensity
  simp only [div_eq_mul_inv]
  exact ((localEntropyWeight_smooth hc n).mul hu).mul contDiff_const

theorem localized_nonneg (hp : 0 < p) (hu : ∀ V, 0 < u V)
    (hb : ∀ x, 0 ≤ x → ψ x ∈ Icc 0 1) (n : ℕ) (V : Configuration N) :
    0 ≤ localizedDensity (localEntropyWeight ψ n) u p V :=
  div_nonneg (mul_nonneg (localEntropyWeight_range hb n V).1 (hu V).le) hp.le

theorem integrated_cost (hn : 0 < N) (hδ : 0 < δ) (hc : ContDiff ℝ ∞ ψ)
    (hk : HasCompactSupport ψ) (hb : ∀ x, 0 ≤ x → ψ x ∈ Icc 0 1)
    (hu : ContDiff ℝ ∞ u) (hpos : ∀ V, 0 < u V) (hub : ∀ V, u V ≤ U) (n : ℕ)
    (hp : 0 < p) :
    let G := localizedDensity (localEntropyWeight ψ n) u p
    let A := score ψ (diagonalCutoff n) u
    Integrable (dissipationDensity G A) ∧
    p * dissipation G A ≤
      (1 + δ) * (∫ V, localEntropyWeight ψ n V * dissipationDensity u (field u) V) +
        (4 / δ + 4) * U * ∫ V : Configuration N, cutoffEnergy ψ (diagonalCutoff n) V := by
  intro G A
  have hs := localized_smooth hu hc n p
  have hs' : HasCompactSupport G := by
    refine HasCompactSupport.of_support_subset_isCompact (localEntropyWeight_compact hk n).isCompact ?_
    intro V hv
    exact subset_tsupport _ (show localEntropyWeight ψ n V ≠ 0 from fun hz =>
      hv (by simp [G,localizedDensity,hz]))
  have hA : HasWeakScore G A := smooth_particle_score hs hs' (score_mul
    (hu.differentiable (by simp)) hpos ((diagonalCutoff_smooth n).differentiable (by simp))
    (hc.differentiable (by simp)) (fun x hx => (hb x hx).1) _)
  have hm : AEStronglyMeasurable (dissipationDensity G A) volume := by
    have hw : AEMeasurable (fun V => G V • A V) volume :=
      aemeasurable_pi_lambda _ fun i => (hA.integrable i).aemeasurable
    have he : dissipationDensity G A = fun V => collisionForm V (G V • A V) / G V / N := by
      funext V
      rw [dissipationDensity,ims_collisionForm_smul]
      by_cases hz : G V = 0
      · simp [hz]
      field_simp
    rw [he]
    exact (((measurable_collisionForm.comp_aemeasurable
      (aemeasurable_id.prodMk hw)).div hs.continuous.aemeasurable).div_const _).aestronglyMeasurable
  have h₁ := (weighted_cost_integrable hu hpos (localEntropyWeight_smooth hc n).continuous
    (localEntropyWeight_compact hk n) (localEntropyWeight_distinct ψ n)).const_mul (1 + δ)
  have h₂ := (cutoffEnergy_integrable (N := N) hk n).const_mul ((4 / δ + 4) * U)
  have h := cost_bound hn hδ (hc.differentiable (by simp)) hb hp (diagonalCutoff n)
    (fun V => ⟨(hpos V).le,hub V⟩)
  have hi : Integrable (fun V => p * dissipationDensity G A V) := by
    refine (h₁.add h₂).mono' (hm.const_mul p) ?_
    filter_upwards with V
    have hv : 0 ≤ p * dissipationDensity G A V := mul_nonneg hp.le (div_nonneg
      (mul_nonneg (collisionForm_nonneg _ _) (localized_nonneg hp hpos hb n V)) (Nat.cast_nonneg _))
    rw [Real.norm_of_nonneg hv]
    exact h V
  have hle := integral_mono hi (h₁.add h₂) h
  simp only [Pi.add_apply] at hle
  rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul,integral_const_mul] at hle
  refine ⟨?_,hle⟩
  simpa only [← mul_assoc,inv_mul_cancel₀ hp.ne',one_mul] using hi.const_mul p⁻¹

end FengWangKac.SmoothParticle
