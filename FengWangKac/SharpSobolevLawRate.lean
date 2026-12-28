import FengWangKac.SharpSobolevFlow
import FengWangKac.SharpSobolevLaw

/-! # Sharp local entropy rates starting only from an initial law -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac.Sharp

variable {L J K T B t : ℝ} {n : ℕ} {f g : Velocity → ℝ}
variable {u b : ℝ → Velocity → ℝ}

theorem local_from_law (hL : 0 < L) (hJ : 0 < J) (hK : 0 < K) (hT : 0 ≤ T) :
    ∃ B > (0:ℝ), ∀ {f : Velocity → ℝ}, SobolevLaw L J K f →
      ∃ u, u 0 =ᵐ[volume] f ∧ SobolevFlow (u 0) u ∧
        (∀ b, IsLandauSolution b →
          ContDiffOn ℝ ∞ (Function.uncurry b) (Ioi 0 ×ˢ univ) → LocallyBoundedLandau b →
          b 0 =ᵐ[volume] f → EqOn u b (Ici 0)) ∧
        ∀ {n : ℕ}, 0 < n →
        (∃ F : ℝ → Configuration n → ℝ, IsWeakKacSolution F ∧
          F 0 =ᵐ[volume] tensorDensity f ∧ UniqueWeakKacFrom F) ∧
        ∀ F : ℝ → Configuration n → ℝ, IsWeakKacSolution F →
          F 0 =ᵐ[volume] tensorDensity f → LocalRates B T F u := by
  obtain ⟨B,hB,h⟩ := local_from_sobolev hL hJ hK hT
  refine ⟨B,hB,?_⟩
  intro f hi
  obtain ⟨g,hg,he,hg'⟩ := hi.representative hJ.le
  obtain ⟨u,hu,hr⟩ := h hg' hg
  have h₀ := hu.reference.initial
  refine ⟨u,(EventuallyEq.of_eq h₀).trans he,by rwa [h₀],
    fun b hb hs hn he' => hu.unique b hb hs hn (he.trans he'.symm),?_⟩
  intro n hn
  obtain ⟨⟨F,hF,hinit,huniq⟩,hx⟩ := hr hn
  have hp := tensorDensity_congr_ae (n := n) he
  exact ⟨⟨F,hF,(EventuallyEq.of_eq hinit).trans hp,huniq⟩,
    fun G hG hi' => hx G hG (hi'.trans hp.symm)⟩

end FengWangKac.Sharp
