import FengWangKac.SharpSobolevRate
import FengWangKac.SharpSobolevKac
import FengWangKac.LandauCompleteInformation

/-! # Uniqueness from the sharp first marginal estimate with Sobolev initial data -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac.Sharp

variable {L J K T B t : ℝ} {n : ℕ} {f g : Velocity → ℝ}
variable {u b : ℝ → Velocity → ℝ}

private theorem compare_rates (hn : 1 ≤ n) (B : ℝ) :
    √(2*B) * (1/(n:ℝ)) ≤ 2 * √(2*B) * √((1:ℝ)/n) * exp (2*B * 0 * √(log n) / 2) := by
  simp only [mul_zero,zero_mul,zero_div,exp_zero,mul_one]
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hs : 1/(n:ℝ) ≤ 1 := one_div_le_one_div_of_le (by norm_num) hp |>.trans_eq one_div_one
  refine mul_le_mul ?_ (le_sqrt_of_sq_le ?_) (by positivity) (by positivity)
  · linarith [sqrt_nonneg (2*B)]
  · rw [sq]
    exact mul_le_of_le_one_right (by positivity) hs

theorem SobolevData.unique (hi : SobolevData L J K (u 0))
    (hL : 0 < L) (hJ : 0 < J) (hK : 0 < K)
    (hu : IsLandauSolution u) (hb : IsLandauSolution b)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hs' : ContDiffOn ℝ ∞ (Function.uncurry b) (Ioi 0 ×ˢ univ))
    (hn : LocallyBoundedLandau u) (hn' : LocallyBoundedLandau b)
    (he : u 0 =ᵐ[volume] b 0) : EqOn u b (Ici 0) := by
  have hc := LandauTopology.continuous_slice hu.exists_frame.choose_spec
  have hc' := LandauTopology.continuous_slice hb.exists_frame.choose_spec
  have h₀ := Measure.eq_of_ae_eq he (hc 0 le_rfl) (hc' 0 le_rfl)
  have hi' : SobolevData L J K (b 0) := h₀ ▸ hi
  intro t ht
  rcases (show 0 ≤ t from ht).eq_or_lt with rfl | ht'
  · exact h₀
  obtain ⟨B,_,hr⟩ := local_rate_of_sobolev hL hJ hK ht'.le
  obtain ⟨_,i₁⟩ := hn t ht'
  obtain ⟨_,i₂⟩ := hn' t ht'
  refine eq_of_common_first_marginals (hc t ht) (hc' t ht)
    (i₁ t ht' le_rfl).1 (i₂ t ht' le_rfl).1 (2*B) 0 ?_
  intro n hN
  obtain ⟨F,hF,hinit,_⟩ := hi.exists_unique_kac hL (hc 0 le_rfl) (show 0 < n from hN)
  have h := hr _ hi hu.nonneg hu.continuous hs hn hu.equation hN F hF (EventuallyEq.of_eq hinit)
  have h' := hr _ hi' hb.nonneg hb.continuous hs' hn' hb.equation hN F hF
    (EventuallyEq.of_eq (by rw [← h₀,hinit]))
  refine ⟨F t,hF.integrable ht,?_,?_⟩
  · exact (h.pointwise t ⟨ht,le_rfl⟩ |>.distance Nat.one_pos hN).trans
      (by simpa only [Nat.cast_one] using compare_rates hN B)
  · exact (h'.pointwise t ⟨ht,le_rfl⟩ |>.distance Nat.one_pos hN).trans
      (by simpa only [Nat.cast_one] using compare_rates hN B)

end FengWangKac.Sharp
