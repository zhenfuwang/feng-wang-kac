import FengWangKac.SharpDataProfile
import FengWangKac.SharpLocalUpper
import FengWangKac.OriginalPaperTopology

/-!
# Sharp local rates with constants depending only on the three data bounds

The initial entropy and Fisher information may vary with the solution.
The constants do not use the particular continuity or local norm bounds
of the given Landau trajectory.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff
namespace FengWangKac.Sharp

variable {l L G H T p M : ℝ}
variable {J K : ℝ} {f : Velocity → ℝ}

theorem local_rate_of_data (hL : 0 < L) (hJ : 0 < J) (hK : 0 < K) (hT : 0 ≤ T) :
    ∃ B > (0:ℝ), ∀ u, ClassicalData L J K (u 0) → (∀ t, 0 ≤ t → ∀ v, 0 ≤ u t v) →
      ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ) →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) → LocallyBoundedLandau u →
      (∀ t, 0 < t → ∀ v,
        deriv (fun s => u s v) t = landauContraction (u t) (u t) v + 8 * π * u t v ^ 2) →
      ∀ {n : ℕ}, 0 < n → ∀ F : ℝ → Configuration n → ℝ, IsWeakKacSolution F →
        F 0 =ᵐ[volume] tensorDensity (u 0) → LocalRates B T F u := by
  obtain ⟨l,hl,U,hU,G,hG,H,hH,hr⟩ := data_reference hL hJ K
  obtain ⟨B,hB,hb⟩ := local_rates_of_reference hl hU hG.le hH.le hT
  refine ⟨B,hB,?_⟩
  intro u hi hp hj hs hn he n h
  obtain ⟨a,h₀,h₁,h₂,ha⟩ := hi.initial hL hJ hK
  obtain ⟨σ,hf⟩ := (IsLandauSolution.of_local_norms hp hj hs hn he).exists_frame
  exact hb u (hr h₀ h₁ h₂ u (hf.upper_trace ha hs hn)) hj hs h

theorem local_rate_of_continuity (hL : 0 < L) (hJ : 0 < J) (hK : 0 < K) (hT : 0 ≤ T) :
    ∃ B > (0:ℝ), ∀ u, ClassicalData L J K (u 0) → (∀ t, 0 ≤ t → ∀ v, 0 ≤ u t v) →
      ContinuousLandauC0 u → ContinuousLandauL1 u →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      (∀ t, 0 < t → ∀ v,
        deriv (fun s => u s v) t = landauContraction (u t) (u t) v + 8 * π * u t v ^ 2) →
      ∀ {n : ℕ}, 0 < n → ∀ F : ℝ → Configuration n → ℝ, IsWeakKacSolution F →
        F 0 =ᵐ[volume] tensorDensity (u 0) → LocalRates B T F u := by
  obtain ⟨B,hB,hb⟩ := local_rate_of_data hL hJ hK hT
  refine ⟨B,hB,?_⟩
  intro u hi hp hu hl hs he n h
  exact hb u hi hp hu.joint hs (local_norms_of_continuity hu hl) he h

end FengWangKac.Sharp
