import FengWangKac.SharpFirstCut
import FengWangKac.KacScoreLocalization
import FengWangKac.FrozenSpatial

/-! # The exact frozen pairing before removing the energy cutoff -/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace ContDiff
namespace FengWangKac.Sharp.First

variable {n : ℕ} {F : Configuration n → ℝ} {A : Configuration n → Configuration n}
    {f : Velocity → ℝ} {G H : ℝ}

theorem frozen_radial (f : Velocity → ℝ) (V p : Configuration n) (c : ℝ) :
    frozenPairing f V (fun i => p i + c • V i) = frozenPairing f V p := by
  unfold frozenPairing
  refine congrArg (fun r : ℝ => r / n) (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
  rw [add_sub_add_comm,← smul_sub,inner_add_left,real_inner_smul_left,
    collisionFlux_orthogonal,mul_zero,add_zero]

theorem frozen_local (m : ℕ) (f : Velocity → ℝ) (V : Configuration n) (A : Configuration n → Configuration n) :
    frozenPairing f V (localizedScore (cut m ∘ energy) A V) = frozenPairing f V (A V) := by
  have he : localizedScore (cut m ∘ energy) A V =
      fun i => A V i + ((cut m (energy V))⁻¹ * (2 * deriv (cut m) (energy V))) • V i := by
    funext i
    rw [localizedScore,particleGradient_comp_energy ((cut_smooth m).differentiable (by simp)),
      smul_smul,Function.comp_apply]
  rw [he,frozen_radial]

theorem localized_frozen (hn : 0 < n) (ha : HasWeakScore F A) (hi : Integrable F)
    (hF : 0 ≤ᵐ[volume] F) (hp : ∀ v, 0 < f v) (hc : ContDiff ℝ 1 (logGradient f))
    (hb : FluxBounds f G H) (hs : ContDiff ℝ ∞ (logTensor (N := n) f)) (m : ℕ) :
    Integrable (fun V => cut m (energy V) * (frozenPairing f V (A V) * F V)) ∧
    (∫ V, kacGenerator ((cut m ∘ energy) * logTensor f) V * F V) =
      - ∫ V, cut m (energy V) * (frozenPairing f V (A V) * F V) := by
  let χ := cut m ∘ @energy n
  let P := localizedDensity χ F 1
  have hχ : ContDiff ℝ ∞ χ := (cut_smooth m).comp contDiff_energy
  have h₀ (V) : 0 ≤ χ V := (cut_mem _ _).1
  have hA := ha.localized hi hχ (cut_compact m) h₀ 1
  have hi' : Integrable P := (hi.bdd_mul hχ.continuous.aestronglyMeasurable
    ((cut_compact m).exists_bound_of_continuous hχ.continuous)).div_const _
  have hn' : 0 ≤ᵐ[volume] P := by
    filter_upwards [hF] with V hv
    exact div_nonneg (mul_nonneg (h₀ V) hv) zero_le_one
  have hk : Function.support P ⊆ lowEnergy (((m:ℝ)+1)/n) n := by
    intro V hv
    change energy V ≤ ((m:ℝ)+1)/n * n
    rw [div_mul_cancel₀ _ (by positivity)]
    by_contra! h
    have hz : χ V = 0 := smoothTransition.zero_of_nonpos (sub_nonpos.mpr h.le)
    exact hv (by simp [P,localizedDensity,hz])
  obtain ⟨_,hfr,he⟩ := hA.frozen hn hi' hn' hk hp hc hb
  have hw : (fun V => frozenPairing f V (localizedScore χ A V) * P V) =
      (fun V => cut m (energy V) * (frozenPairing f V (A V) * F V)) := by
    funext V
    unfold P localizedDensity χ
    rw [frozen_local,Function.comp_apply,div_one]
    ring
  refine ⟨hw ▸ hfr,?_⟩
  rw [← hw,← he]
  apply integral_congr_ae
  filter_upwards [kacGenerator_mul_energy_ae ((cut_smooth m).differentiable (by simp)) hs]
    with V hv
  rw [hv]
  simp only [localizedDensity,χ,Function.comp_apply,div_one]
  ring

end FengWangKac.Sharp.First
