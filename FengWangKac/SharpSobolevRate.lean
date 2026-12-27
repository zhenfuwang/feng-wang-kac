import FengWangKac.SharpSobolevData
import FengWangKac.SharpControlSlices
import FengWangKac.SharpSliceLimit
import FengWangKac.SharpSliceShift

/-!
# The sharp local upper bound with weak initial logarithmic derivatives

The time shift may depend on the solution. The final constant depends
only on the prescribed data envelopes and the time horizon. The initial
values of the particle solution are specified up to null sets.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff
namespace FengWangKac.Sharp

variable {l L G H T p M : ℝ}
variable {J K : ℝ} {f : Velocity → ℝ}
open Filter
open scoped Topology

theorem local_rate_of_sobolev (hL : 0 < L) (hJ : 0 < J) (hK : 0 < K) (hT : 0 ≤ T) :
    ∃ B > (0:ℝ), ∀ u, SobolevData L J K (u 0) → (∀ t, 0 ≤ t → ∀ v, 0 ≤ u t v) →
      ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ) →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) → LocallyBoundedLandau u →
      (∀ t, 0 < t → ∀ v,
        deriv (fun s => u s v) t = landauContraction (u t) (u t) v + 8 * π * u t v ^ 2) →
      ∀ {n : ℕ}, 0 < n → ∀ F : ℝ → Configuration n → ℝ, IsWeakKacSolution F →
        F 0 =ᵐ[volume] tensorDensity (u 0) → LocalRates B T F u := by
  let a := SobolevData.bounds hL hJ hK
  obtain ⟨U,hU,G,hG,H,hH,hc⟩ := classical_slices a
  obtain ⟨B,hB,hb⟩ := translated_rates hU hG hH hT
  refine ⟨B,hB,?_⟩
  intro u hi hp hj hs hn he n hN F hF h₀
  have h := IsLandauSolution.of_local_norms hp hj hs hn he
  obtain ⟨σ,hσ⟩ := h.exists_frame
  have ha : InitialControl a (u 0) :=
    hi.control (LandauTopology.continuous_slice hσ 0 le_rfl) hL hJ hK
  obtain ⟨τ,hτ,hw⟩ := hc u σ ha hσ hs hn
  let δ := fun i => τ * Sobolev.radius i
  have hd (i) : 0 < δ i := mul_pos hτ (Sobolev.radius_pos _)
  have ht (i) : δ i ≤ τ := mul_le_of_le_one_right hτ.le (Sobolev.radius_le _)
  have ht' : Tendsto δ atTop (𝓝 0) := by
    have hlim : Tendsto Sobolev.radius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [mul_zero] using hlim.const_mul τ
  choose Q hQ hq hr using fun i => hb u h hs hn (δ i) (hd i) (hw (δ i) (hd i) (ht i)) hN
  exact slice_rates_limit (controlled_inputs ha hσ hs hn) hN hT hF h₀
    (fun i => (hd i).le) ht' hQ hq hr

theorem local_rate_of_sobolev_continuity (hL : 0 < L) (hJ : 0 < J) (hK : 0 < K) (hT : 0 ≤ T) :
    ∃ B > (0:ℝ), ∀ u, SobolevData L J K (u 0) → (∀ t, 0 ≤ t → ∀ v, 0 ≤ u t v) →
      ContinuousLandauC0 u → ContinuousLandauL1 u →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      (∀ t, 0 < t → ∀ v,
        deriv (fun s => u s v) t = landauContraction (u t) (u t) v + 8 * π * u t v ^ 2) →
      ∀ {n : ℕ}, 0 < n → ∀ F : ℝ → Configuration n → ℝ, IsWeakKacSolution F →
        F 0 =ᵐ[volume] tensorDensity (u 0) → LocalRates B T F u := by
  obtain ⟨B,hB,hb⟩ := local_rate_of_sobolev hL hJ hK hT
  refine ⟨B,hB,?_⟩
  intro u hi hp hu hl hs he n h
  exact hb u hi hp hu.joint hs (local_norms_of_continuity hu hl) he h

end FengWangKac.Sharp
