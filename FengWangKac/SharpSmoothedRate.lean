import FengWangKac.SharpDifferences

/-! # Rate for the first marginal of the smoothed problem -/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff
namespace FengWangKac.Sharp

variable {l L G H T p M : ℝ}

namespace Balance

theorem choose_moment (hp : 1 < p) (hp' : p ≤ 2) :
    ∃ t > (0:ℝ), ∃ r : ℕ, 0 < r ∧ 2-p + (r:ℝ)⁻¹ ≤ 1 ∧ r ≤ 2*t ∧
      ∃ η > (0:ℝ), η ≤ 1/2 ∧ η < 1/(100*t) := by
  let t := (p-1)⁻¹
  have hd := sub_pos.mpr hp
  have ht : 0 < t := inv_pos.mpr hd
  have hu : 1 ≤ t := (one_le_inv₀ hd).mpr (by linarith)
  have hr : 0 < ⌈t⌉₊ := Nat.ceil_pos.mpr ht
  refine ⟨t,ht,⌈t⌉₊,hr,?_,?_,1/(200*t),by positivity,?_,?_⟩
  · have h := one_div_le_one_div_of_le ht (Nat.le_ceil t)
    rw [one_div,one_div,show t⁻¹ = p-1 from inv_inv _] at h
    linarith
  · linarith [Nat.ceil_lt_add_one ht.le]
  · exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

end Balance

theorem smoothed_first_rate (hl : 0 < l) (hL : 0 < L) (G H : ℝ) (hT : 0 ≤ T)
    (hp : 1 < p) (hp' : p ≤ 2) (hM : 0 < M) :
    ∃ η > (0:ℝ), ∃ D ≥ (0:ℝ), ∃ n₀, ∀ u, Reference l L G H u →
      ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ) → AllPowers u T p M →
      SmoothFirstBound u T η D n₀ := by
  obtain ⟨t,ht,r,hr,hr',hrt,η,hη,he,he'⟩ := Balance.choose_moment hp hp'
  obtain ⟨hl',hL',hc,hQ⟩ := common_constants hl hL hp hM
  obtain ⟨K,hK,n₀,hd⟩ := Balance.differences hl' hL' G H hc hQ hr ht hrt hη he he'
  obtain ⟨a,ha,b,d,hz⟩ := Balance.separation hl hL G p M
  have hb : 0 ≤ Balance.trajectoryCost l L G H p M K d r :=
    Balance.rateCost_nonneg _ _ _ _ _ _ _ _ _ _ _
  refine ⟨η,hη,_,First.rateConstant_nonneg (by positivity : 0 < a/4) hb hM.le hT,
    max n₀ (3*(8*(8*r+4))),fun u hu hj hP => ?_⟩
  exact Balance.smooth_rate hT hu hj hp hp' hM hP hη hr hr' ha hz hK hd

end FengWangKac.Sharp
