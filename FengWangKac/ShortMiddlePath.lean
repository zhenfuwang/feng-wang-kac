import FengWangKac.ShortMiddleBasic

/-!
# The unnormalized high-energy path

Multiplication by the high-energy weight preserves the weak equation.
The resulting laws admit a common pointwise integrable majorant which
itself satisfies the same weighted Gaussian product bound.
-/

noncomputable section
open MeasureTheory Real
open scoped ContDiff

namespace FengWangKac.ShortMiddle

open ShortTail

variable {N : ℕ} {L : ℝ} {D F : ℝ → Configuration N → ℝ}

structure ParticlePath (L : ℝ) (D : ℝ → Configuration N → ℝ) : Prop where
  pos : 0 < L
  integrable : ∀ t, 0 ≤ t → Integrable (D t)
  bound : ∀ t, 0 ≤ t → Dominated L (D t)
  weak : ∀ φ : Configuration N → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∀ t : ℝ, 0 ≤ t →
      IntervalIntegrable (fun r => ∫ V, kacGenerator φ V * D r V) volume 0 t ∧
      (∫ V, φ V * D t V) =
        (∫ V, φ V * D 0 V) + ∫ r in (0 : ℝ)..t, ∫ V, kacGenerator φ V * D r V

theorem branch_path {a : InitialBounds} {f : Velocity → ℝ} (hF : IsWeakKacSolution F)
    (hn : 0 < N) (hi : InitialDensity a f) (h₀ : F 0 =ᵐ[volume] tensorDensity f) :
    ParticlePath a.L₀ (fun t => branch a.L₀ (F t)) := by
  refine ⟨a.gaussian_pos,?_,dominated hF hn hi h₀,?_⟩
  · intro t ht
    refine (hF.integrable ht).bdd_mul' (weight_measurable _).aestronglyMeasurable (c := 1) ?_
    filter_upwards with V
    rw [Real.norm_of_nonneg (weight_range _ _).1]
    exact (weight_range _ _).2
  intro φ hφ hk t ht
  let χ (r : ℝ) := 1 - smoothCutoff a.L₀ (r/N)
  have hc : ContDiff ℝ ∞ χ := contDiff_const.sub
    ((smoothCutoff_smooth _).comp (contDiff_id.div_const _))
  obtain ⟨_,hj,he⟩ := hF.weak ((χ ∘ energy) * φ) ((hc.comp contDiff_energy).mul hφ)
    hk.mul_left t ht
  have hg (r : ℝ) : (∫ V, kacGenerator φ V * branch a.L₀ (F r) V) =
      ∫ V, kacGenerator ((χ ∘ energy) * φ) V * F r V := by
    refine integral_congr_ae ?_
    filter_upwards [kacGenerator_mul_energy_ae (hc.differentiable (by simp)) hφ] with V hv
    change kacGenerator φ V * (χ (energy V) * F r V) = _
    rw [hv]
    ring
  have hf (r : ℝ) : (∫ V, φ V * branch a.L₀ (F r) V) =
      ∫ V, (((χ ∘ energy) * φ : Configuration N → ℝ) V) * F r V := by
    refine integral_congr_ae ?_
    filter_upwards with V
    change φ V * (χ (energy V) * F r V) = χ (energy V) * φ V * F r V
    ring
  simp_rw [hg,hf]
  exact ⟨hj,he⟩

def majorant (L : ℝ) (V : Configuration N) :=
  exp (-2 * (N:ℝ)) * tensorDensity (reference L) V / exp (energyTilt L * energy V)

theorem majorant_pos (hL : 0 < L) (V : Configuration N) : 0 < majorant L V :=
  div_pos (mul_pos (exp_pos _) (tensorDensity_pos (reference_pos hL) V)) (exp_pos _)

theorem majorant_bound (hL : 0 < L) : Dominated L (majorant (N := N) L) := by
  filter_upwards with V
  exact ⟨(majorant_pos hL _).le,(mul_div_cancel₀ _ (exp_pos _).ne').le⟩

theorem majorant_integrable (hL : 0 < L) : Integrable (majorant (N := N) L) := by
  have hi := (tensorDensity_integrable (N := N) (reference_integrable hL)).const_mul
    (exp (-2 * (N:ℝ)))
  refine hi.mono' (hi.aemeasurable.div
    (continuous_const.mul continuous_energy).rexp.aemeasurable).aestronglyMeasurable ?_
  filter_upwards [(majorant_bound hL).plain hL] with V hv
  rw [Real.norm_of_nonneg (majorant_pos hL _).le]
  exact hv

namespace ParticlePath

theorem le (h : ParticlePath L D) (t : ℝ) (ht : 0 ≤ t) :
    ∀ᵐ V ∂volume, 0 ≤ D t V ∧ D t V ≤ majorant L V := by
  filter_upwards [h.bound t ht] with V hv
  exact ⟨hv.1,(le_div_iff₀' (exp_pos _)).mpr hv.2⟩

end ParticlePath
end FengWangKac.ShortMiddle
