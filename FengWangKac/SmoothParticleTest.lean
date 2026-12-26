import FengWangKac.InitialParticleFisher
import FengWangKac.IMS
import FengWangKac.SpatialProfile

/-!
# Testing entropy estimates on smooth particle approximations

Multiplication by a spatial cutoff introduces zeros, so we characterize
the score by the product of the density and the field. This also treats
a smooth density that vanishes in a neighborhood of the diagonals.
-/

noncomputable section
open MeasureTheory Real
open scoped ContDiff InnerProductSpace

namespace FengWangKac

variable {N : ℕ} {F : Configuration N → ℝ} {A : Configuration N → Configuration N}

theorem smooth_particle_score (hF : ContDiff ℝ ∞ F) (hk : HasCompactSupport F)
    (ha : ∀ V i, F V • A V i = particleGradient F i V) : HasWeakScore F A := by
  have hi : Integrable F := hF.continuous.integrable_of_hasCompactSupport hk
  have h₁ : ContDiff ℝ 1 F := hF.of_le (by simp)
  have hd := h₁.differentiable le_rfl
  have hg (i : Fin N) := contDiff_particleGradient hF i
  have hs (i : Fin N) := compact_particleGradient hd hk i
  constructor
  · intro i
    simp_rw [ha]
    exact (hg i).continuous.integrable_of_hasCompactSupport (hs i)
  intro i X hx hX
  have he := integral_particleDivergence_one (h₁.smul hx) hX.smul_left i
  have hf := ParticleFisher.divergence_int hi (⟨X,hx,hX⟩ : ParticleFisher.testSpace N) i
  have heq (V) : ⟪A V i,X V⟫_ℝ * F V = ⟪particleGradient F i V,X V⟫_ℝ := by
    rw [← ha,real_inner_smul_left,mul_comm]
  have hj : Integrable (fun V => ⟪particleGradient F i V,X V⟫_ℝ) := by
    apply ((hg i).continuous.inner hx.continuous).integrable_of_hasCompactSupport
    refine HasCompactSupport.of_support_subset_isCompact hX.isCompact ?_
    intro V hv
    exact subset_tsupport X (show X V ≠ 0 from fun hz => hv (by simp [hz]))
  simp_rw [heq]
  rw [eq_neg_iff_add_eq_zero,← integral_add hf hj]
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards with V
  rw [particleDivergence_smul (hd V) (hx.differentiable le_rfl V),mul_comm]

theorem smooth_particle_entropy {f : Velocity → ℝ} (hp : ∀ v, 0 < f v) (hc : Continuous f)
    (hm : (∫ v, f v) = 1) (hF : Continuous F) (hk : HasCompactSupport F)
    (hn : ∀ V, 0 ≤ F V) (h : (∫ V, F V) = 1) : EntropyPair F (tensorDensity f) := by
  refine ⟨ae_of_all _ hn,ae_of_all _ (tensorDensity_pos hp),h,tensorDensity_mass_one hm,?_⟩
  have ht : Continuous (tensorDensity (N := N) f) := by unfold tensorDensity; fun_prop
  have he : entropyDensity F (tensorDensity f) = fun V =>
      F V * log (F V) - F V * log (tensorDensity f V) := by
    funext V
    by_cases hv : F V = 0
    · simp [entropyDensity,hv]
    rw [entropyDensity,log_div hv (tensorDensity_pos hp V).ne',mul_sub]
  rw [he]
  apply ((continuous_mul_log.comp hF).sub (hF.mul (ht.log
    fun V => (tensorDensity_pos hp V).ne'))).integrable_of_hasCompactSupport
  refine HasCompactSupport.of_support_subset_isCompact hk.isCompact ?_
  intro V hv
  exact subset_tsupport F (show F V ≠ 0 from fun hz => hv (by simp [hz]))

/-- The same constants as in Proposition 3.5, written in terms of
absolute dissipation and the time-dependent logarithmic test. -/
theorem smooth_entropy_estimate (G H K l L : ℝ) (hK : 0 < K) (hl : 0 < l) (hL : 0 < L) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {N : ℕ}, 0 < N → ∀ (f : Velocity → ℝ) (F : Configuration N → ℝ)
      (A : Configuration N → Configuration N), GaussianProfile l L f →
      ContDiff ℝ (1 + 1) f → FluxBounds f G H →
      ContDiff ℝ ∞ F → (∀ V, 0 ≤ F V) → (∫ V, F V) = 1 →
      Function.support F ⊆ lowEnergy K N → (∀ V i, F V • A V i = particleGradient F i V) →
      Integrable (dissipationDensity F A) → ∀ R : ℝ, 0 < R →
      -(∫ V, logTestDensity f F V) - C * R * (normalizedEntropy F (tensorDensity f) + 1 / N)
        - C * exp (-c * R ^ 2) ≤ dissipation F A := by
  obtain ⟨C,c,hC,hc,he⟩ := ims_defect_estimate G H K l L hK hl hL
  refine ⟨C,c,hC,hc,?_⟩
  intro n hn f F A hf hr hfl hF hpos hm hs hg hi R hR
  have hk := HasCompactSupport.of_support_subset_isCompact (lowEnergy_isCompact K n) hs
  have hp := smooth_particle_entropy hf.pos hr.continuous hf.mass hF.continuous hk hpos hm
  have hw := (smooth_particle_score hF hk hg).relative hp.integrable_left hs
    (contDiff_logGradient hf.pos hr).continuous
  have ha : Integrable (dissipationDensity F (absoluteScore f (shiftScore f A))) := by
    rwa [absolute_shiftScore]
  have h := (SpatialEntropyData.of_profile hf hl hL hr hfl hp.integrable_left hp.nonneg
    hs hw ha).balance hf.pos hp.integrable_left hs
  rw [absolute_shiftScore] at h
  linarith only [h,he hn f F _ hf hr hfl hp hs hw ha R hR]

end FengWangKac
