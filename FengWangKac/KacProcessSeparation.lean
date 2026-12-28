import FengWangKac.KacProcessIdentity
import FengWangKac.SharpDifferenceRadial

/-! # Local integrability of functions of one pair separation -/

noncomputable section
open MeasureTheory Filter Real Set
open scoped ContDiff Topology ENNReal

namespace FengWangKac.KacProcess
open ParticleFisher

variable {N : ℕ} {a : InitialBounds} {W R : RadialWeight N}
variable {f g φ : Configuration N → ℝ} {F G : ℝ → Configuration N → ℝ}
variable {μ ν : Measure (Configuration N)} {t s r c B : ℝ} {A D : Set (Configuration N)}
variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {X Y : ℝ → Ω → Configuration N}
variable {hn : 0 < N} {H : Ω → ℝ} {U : Set Ω}
open KacDiffusion Finset Metric Sharp.Difference
variable {z : Velocity} {V : Configuration N} {δ C K D : ℝ}
  {i j : Fin N} {k : Fin 3} {S : Set (Configuration N)}

private def shear (h : i ≠ j) : Configuration N ≃ₗ[ℝ] Configuration N where
  toFun V := Function.update V i (V i - V j)
  invFun V := Function.update V i (V i + V j)
  left_inv V := by simp [Function.update_of_ne h.symm]
  right_inv V := by simp [Function.update_of_ne h.symm]
  map_add' V U := by
    ext k
    by_cases hk : k = i
    · subst k
      simp
      ring
    simp [Function.update_of_ne hk]
  map_smul' c V := by
    ext k
    by_cases hk : k = i
    · subst k
      simp [mul_sub]
    simp [Function.update_of_ne hk]

private theorem change_variables (e : Configuration N ≃ₗ[ℝ] Configuration N)
    (hf : Integrable f) : Integrable (f ∘ e) := by
  refine (integrable_map_equiv e.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv f).mp ?_
  change Integrable f (Measure.map e.toLinearMap volume)
  have he : LinearMap.det e.toLinearMap ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact e.det.ne_zero
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ he]
  exact hf.smul_measure ENNReal.ofReal_ne_top

/-- One relative coordinate may carry an integrable singularity without
any cutoff on the other particle positions. -/
theorem relative_product (h : i ≠ j) {g b : Velocity → ℝ} (hg : Integrable g)
    (hb : Integrable b) :
    Integrable (fun V : Configuration N =>
      g (V i - V j) * ∏ k ∈ univ.erase i, b (V k)) := by
  let p := fun k : Fin N => if k = i then g else b
  have hp (k) : Integrable (p k) := by
    by_cases hk : k = i <;> simp only [p,hk,if_true,if_false]
    · exact hg
    exact hb
  have hi : Integrable (fun V : Configuration N => ∏ k, p k (V k)) :=
    Integrable.fintype_prod (μ := fun _ => volume) hp
  refine (change_variables (shear h) hi).congr (ae_of_all _ fun V => ?_)
  simp only [Function.comp_apply]
  rw [← Finset.mul_prod_erase _ _ (mem_univ i)]
  refine congrArg₂ (· * ·) (by simp [p,shear]) (Finset.prod_congr rfl fun k hk => ?_)
  have he := Finset.ne_of_mem_erase hk
  simp [p,he,shear]

theorem pair_integrable {g : Velocity → ℝ} (hg : Integrable g)
    (h : i ≠ j) (hS : IsCompact S) : IntegrableOn (fun V => g (V i - V j)) S := by
  let e := shear h
  obtain ⟨R,hR⟩ := hS.exists_bound_of_continuousOn e.toContinuousLinearEquiv.continuous.continuousOn
  let p := fun k : Fin N => if k = i then g else
      (closedBall (0 : Velocity) R).indicator (fun _ => (1:ℝ))
  have hp (k) : Integrable (p k) := by
    by_cases hk : k = i
    · simpa only [p,if_pos hk] using hg
    simp only [p,if_neg hk]
    exact (integrableOn_const (isCompact_closedBall _ _).measure_ne_top).integrable_indicator
      measurableSet_closedBall
  have hi : Integrable (fun V : Configuration N => ∏ k, p k (V k)) :=
    Integrable.fintype_prod (μ := fun _ => volume) hp
  refine (change_variables e hi).integrableOn.congr_fun ?_ hS.measurableSet
  intro V hV
  simp only [Function.comp_apply]
  rw [prod_eq_single i]
  · simp [p,e,shear]
  · intro k _ hk
    have hs : e V k ∈ closedBall (0 : Velocity) R := by
      rw [mem_closedBall,dist_zero_right]
      exact (norm_le_pi_norm (e V) k).trans (hR V hV)
    simp [p,hk,hs]
  · simp

theorem radial_pair (W : RadialWeight N) (h : i ≠ j) (hS : IsCompact S) :
    Integrable (S.indicator (fun V => radialCost (V i - V j))) W.law := by
  rw [W.integrable_iff]
  have hw : Continuous W.density := (W.smooth.comp contDiff_energy).continuous
  have hi := (pair_integrable radial_int h hS).mul_continuousOn hw.continuousOn hS
  refine (hi.integrable_indicator hS.measurableSet).congr ?_
  filter_upwards with V
  by_cases hv : V ∈ S <;> simp [hv]

end FengWangKac.KacProcess
