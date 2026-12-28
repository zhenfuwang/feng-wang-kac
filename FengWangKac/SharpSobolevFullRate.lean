import FengWangKac.SharpFullMarginal
import FengWangKac.SharpSobolevLawRate

/-! # One Sobolev flow and one family of particle laws work for every time horizon -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac.Sharp

variable {L J K T B t : ℝ} {n : ℕ} {f g : Velocity → ℝ}
variable {u b : ℝ → Velocity → ℝ}

/-- The constants are chosen for the entire class of initial laws before
constructing either solution. Neither solution depends on the horizon. -/
theorem rates_from_law (hL : 0 < L) (hJ : 0 < J) (hK : 0 < K) :
    ∃ C : ℝ → ℝ, (∀ T, 0 ≤ T → 0 < C T) ∧
    ∀ {f : Velocity → ℝ}, SobolevLaw L J K f →
      ∃ u, u 0 =ᵐ[volume] f ∧ SobolevFlow (u 0) u ∧
      ∀ {n : ℕ}, 0 < n →
        (∃ F : ℝ → Configuration n → ℝ, IsWeakKacSolution F ∧
          F 0 =ᵐ[volume] tensorDensity f ∧ UniqueWeakKacFrom F) ∧
        ∀ F : ℝ → Configuration n → ℝ, IsWeakKacSolution F →
          F 0 =ᵐ[volume] tensorDensity f →
          ∀ T, 0 ≤ T → FiniteRate (C T) T u F ∧ LocalRates (C T) T F u := by
  choose B hB hr using fun T : ℝ =>
    local_rate_of_sobolev hL hJ hK (le_max_left 0 T)
  refine ⟨B,fun T _ => hB T,?_⟩
  intro f hi
  obtain ⟨g,hg,he,hg'⟩ := hi.representative hJ.le
  obtain ⟨u,hu⟩ := hg'.flow hg hL hJ hK
  have h₀ := hu.reference.initial
  have he' := (EventuallyEq.of_eq h₀).trans he
  refine ⟨u,he',by rwa [h₀],?_⟩
  intro n hn
  obtain ⟨F,hF,hinit,huniq⟩ := hg'.exists_unique_kac hL hg hn
  refine ⟨⟨F,hF,(EventuallyEq.of_eq hinit).trans (tensorDensity_congr_ae he),huniq⟩,?_⟩
  intro G hG hG₀ T hT
  have h := hu.complete
  have hi' : SobolevData L J K (u 0) := by rwa [h₀]
  have hx := hr T u hi' h.nonneg h.joint h.smooth h.norms h.equation hn G hG
    (hG₀.trans (tensorDensity_congr_ae he'.symm))
  rw [max_eq_right hT] at hx
  exact ⟨hx.finite (hB T).le hT hn,hx⟩

end FengWangKac.Sharp
