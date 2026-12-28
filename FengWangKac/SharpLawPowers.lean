import FengWangKac.SharpSobolevPowers
import FengWangKac.SharpSobolevLaw
import FengWangKac.SharpTailSupremum

/-! # The power proposition from the initial law with weak logarithmic derivatives -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac.Sharp

variable {L J K T B t : ℝ} {n : ℕ} {f g : Velocity → ℝ}
variable {u b : ℝ → Velocity → ℝ}

/-- One global reference trajectory realizes the power estimates for all
horizons. The exponent and bound are uniform over the initial laws. -/
theorem powers_from_law (hL : 0 < L) (hJ : 0 < J) (hK : 0 < K) :
    ∃ p M : ℝ → ℝ, (∀ T, 0 ≤ T → p T ∈ Ioo (1:ℝ) 2 ∧ 0 < M T) ∧
    ∀ {f : Velocity → ℝ}, SobolevLaw L J K f →
      ∃ u, u 0 =ᵐ[volume] f ∧ SobolevFlow (u 0) u ∧
        (∀ T, 0 ≤ T → AllPowers u T (p T) (M T)) ∧
        ∀ {n : ℕ}, 0 < n →
          (∃ F : ℝ → Configuration n → ℝ, IsWeakKacSolution F ∧
            F 0 =ᵐ[volume] tensorDensity f ∧ UniqueWeakKacFrom F) ∧
          ∀ h : ℝ, 0 < h → h ≤ 1 →
            ∃ P : ℝ → Configuration n → ℝ, IsWeakKacSolution P ∧
              P 0 = tensorDensity (smooth h (u 0)) ∧ UniqueWeakKacFrom P := by
  choose p hp M hM h using fun T : ℝ => powers_of_sobolev hL hJ hK (le_max_left 0 T)
  refine ⟨p,M,fun T _ => ⟨hp T,hM T⟩,?_⟩
  intro f hi
  obtain ⟨g,hg,he,hg'⟩ := hi.representative hJ.le
  obtain ⟨u,hu⟩ := hg'.flow hg hL hJ hK
  have h₀ := hu.reference.initial
  have hw : SobolevFlow (u 0) u := by rwa [h₀]
  have hd : SobolevData L J K (u 0) := by rwa [h₀]
  refine ⟨u,(EventuallyEq.of_eq h₀).trans he,hw,?_,?_⟩
  · intro T hT n hn
    simpa only [max_eq_right hT] using (h T u hd hw).1 (N := n) hn
  intro n hn
  obtain ⟨F,hF,hinit,huniq⟩ := hg'.exists_unique_kac hL hg hn
  exact ⟨⟨F,hF,(EventuallyEq.of_eq hinit).trans (tensorDensity_congr_ae he),huniq⟩,
    (h 0 u hd hw).2 hn⟩

end FengWangKac.Sharp
