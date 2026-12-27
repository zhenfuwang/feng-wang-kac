import FengWangKac.SharpCrossKernel

/-! # Absorb the near-field contribution at a fixed separation scale -/

noncomputable section
open MeasureTheory Real
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Cross
open DualFlux

variable {N r : ℕ} {l L G H p M B D I c Q d : ℝ} {f g s : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {φ : Velocity → Velocity}

theorem near_integral (hd : 0 < d) (hd' : 2*d ≤ 1)
    (hm : Measurable s) (hs : ∀ v, 0 ≤ s v) (hf : ∀ v, 0 ≤ f v)
    (hfm : Measurable f) (hle : ∀ v, f v ≤ s v)
    (hc : 0 < c) (ht : Common.Tail s c Q) (hh : Hardy s I)
    (hφ : Continuous φ) (hi : Integrable (fun v => cost φ v * s v)) :
    Integrable (nearTerm d f s φ) ∧ |∫ z, nearTerm d f s φ z| ≤
      2 * √(2*d) * nearCost c Q I * ∫ v, cost φ v * s v := by
  obtain ⟨hj,hb⟩ := major_integral hd' hm hs hc ht hh hφ hi
  let U := nearMajor d s φ
  have hi' : Integrable U (volume.prod volume) := hj
  have hk : Integrable (fun z => U z + U z.swap) (volume.prod volume) := hi'.add'' hi'.swap
  have hn : Measurable (nearTerm d f s φ) :=
    (measurable_const.sub (measurable_far d)).mul (measurable_mixed hfm hm hφ.measurable)
  have he := ae_of_all (volume.prod volume) (near_major hd hs hf hle φ)
  refine ⟨hk.mono' hn.aestronglyMeasurable he,?_⟩
  change |∫ z, nearTerm d f s φ z ∂volume.prod volume| ≤ _
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hk he).trans ?_
  have hu : Integrable (fun z => U z.swap) (volume.prod volume) := hi'.swap
  rw [integral_add hi' hu,integral_prod_swap U]
  exact (add_le_add hb hb).trans_eq (by ring)

open Filter Topology in
theorem small_scale {a : ℝ} (ha : 0 < a) (c Q I : ℝ) :
    ∃ d : ℝ, 0 < d ∧ 2*d ≤ 1 ∧ 2 * √(2*d) * nearCost c Q I ≤ a := by
  have ht : Tendsto (fun d : ℝ => 2 * √(2*d) * nearCost c Q I) (𝓝[>] 0) (𝓝 0) := by
    have hu : Continuous (fun d : ℝ => 2 * √(2*d) * nearCost c Q I) := by fun_prop
    simpa using (hu.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  have hd : ∀ᶠ d : ℝ in 𝓝[>] 0, 2*d ≤ 1 := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with d h
    linarith
  have hp : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  exact (hp.and (hd.and (ht.eventually (gt_mem_nhds ha)))).exists.imp
    fun _ h => ⟨h.1,h.2.1,h.2.2.le⟩

end FengWangKac.Sharp.Cross
