import FengWangKac.LandauTopologySpaces
import FengWangKac.LocalLandauProfile

/-!
# Equivalent continuity conditions for the Landau solution

A Gaussian envelope on each finite interval yields a common tail for
the density and dominated convergence in L¹. The reverse implications
use compactness in time. For the version with continuous scalar mass
we also use the lower barrier to rule out a nonintegrable slice.
-/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff

namespace FengWangKac
open LandauTopology

variable {a : InitialBounds} {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}

theorem LocalGaussianUpper.uniform_tails (hg : LocalGaussianUpper u)
    (h : IsClassicalLandauSolution u σ) : UniformLandauTails u := by
  intro T hT ε hε
  obtain ⟨A,_,α,hα,hb⟩ := hg T hT.le
  refine ⟨√(A/ε/α),?_⟩
  intro t ht v hv
  rw [abs_of_nonneg (h.nonneg _ ht.1 v)]
  refine (hb t ht v).trans ?_
  simpa only [gaussianBarrier,zero_mul,sub_zero] using
    (gaussianBarrier_tail hα (le_refl (0:ℝ)) hε ht.1 hv)

theorem LocalGaussianUpper.continuousL1 (hg : LocalGaussianUpper u)
    (h : IsClassicalLandauSolution u σ) : ContinuousLandauL1 u := by
  have hint (t) (ht : 0 ≤ t) : Integrable (u t) := by
    obtain ⟨A,_,α,hα,hb⟩ := hg t ht
    refine ((gaussian_integrable_velocity hα).const_mul A).mono'
      (continuous_slice h t ht).aestronglyMeasurable ?_
    exact ae_of_all _ fun v => by
      rw [Real.norm_of_nonneg (h.nonneg _ ht v)]
      exact hb t ⟨ht,le_rfl⟩ v
  let g (t : ℝ) : Velocity →₁[volume] ℝ :=
    Integrable.toL1 _ (hint (max t 0) (le_max_right _ _))
  have he (t) (ht : 0 ≤ t) : ⇑(g t) =ᵐ[volume] u t := by
    refine (hint (max t 0) (le_max_right _ _)).coeFn_toL1.trans ?_
    rw [max_eq_left ht]
  refine ⟨g,continuous_Ici ?_,he⟩
  intro T hT t ht
  obtain ⟨A,_,α,hα,hb⟩ := hg T hT.le
  have hd : ContinuousOn (fun s => ∫ v, dist (u s v) (u t v)) (Icc 0 T) := by
    refine continuousOn_of_dominated (F := fun s v => dist (u s v) (u t v))
      (fun s hs => ((continuous_slice h _ hs.1).dist
        (continuous_slice h _ ht.1)).aestronglyMeasurable)
      ?_ (((gaussian_integrable_velocity hα).const_mul A).const_mul 2) ?_
    · intro s hs
      filter_upwards with v
      rw [Real.norm_of_nonneg dist_nonneg,Real.dist_eq,two_mul]
      exact (abs_sub _ _).trans (by
        rw [abs_of_nonneg (h.nonneg _ hs.1 v),abs_of_nonneg (h.nonneg _ ht.1 v)]
        exact add_le_add (hb _ hs v) (hb _ ht v))
    · filter_upwards with v
      have hv : ContinuousOn (fun s => u s v) (Icc 0 T) :=
        h.continuous.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun s hs => ⟨hs.1,mem_univ _⟩)
      simp only [Real.dist_eq]
      exact (hv.sub continuousOn_const).abs
  have heq (s : ℝ) (hs : s ∈ Icc 0 T) :
      dist (g s) (g t) = ∫ v, dist (u s v) (u t v) := by
    rw [L1.dist_eq_integral_dist]
    refine integral_congr_ae ?_
    filter_upwards [he s hs.1,he t ht.1] with v h₁ h₂
    rw [h₁,h₂]
  have hc : ContinuousOn (fun s => dist (g s) (g t)) (Icc 0 T) := hd.congr heq
  exact tendsto_iff_dist_tendsto_zero.mpr (by simpa only [dist_self] using (hc t ht).tendsto)

namespace IsClassicalLandauSolution

variable (h : IsClassicalLandauSolution u σ) (hi : InitialDensity a (u 0))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
include h hi hs

theorem local_norms_iff_c0_mass :
    LocallyBoundedLandau u ↔ ContinuousLandauC0 u ∧ ∀ t, 0 ≤ t → (∫ v, u t v) = 1 := by
  constructor
  · intro hb
    have hg := h.local_upper_of_local_norms hi hb
    exact ⟨(hg.uniform_tails h).continuousC0 h,h.mass_of_local_upper hi hs hg⟩
  exact fun ⟨hc,hm⟩ => local_norms_of_unit_mass hc.ceiling hm

theorem local_norms_iff_c0_continuous_mass :
    LocallyBoundedLandau u ↔ ContinuousLandauC0 u ∧
      ContinuousOn (fun t => ∫ v, u t v) (Ici 0) := by
  constructor
  · intro hb
    obtain ⟨hc,hm⟩ := (h.local_norms_iff_c0_mass hi hs).mp hb
    exact ⟨hc,continuousOn_const.congr (fun t ht => hm t ht)⟩
  exact fun ⟨hc,hm⟩ => h.local_norms_of_continuous_mass hi hc.ceiling hm

theorem local_norms_iff_ceiling_continuous_mass :
    LocallyBoundedLandau u ↔ LocalLandauCeiling u ∧
      ContinuousOn (fun t => ∫ v, u t v) (Ici 0) := by
  constructor
  · intro hb
    obtain ⟨hc,hm⟩ := (h.local_norms_iff_c0_continuous_mass hi hs).mp hb
    exact ⟨hc.ceiling,hm⟩
  exact fun ⟨hc,hm⟩ => h.local_norms_of_continuous_mass hi hc hm

theorem local_norms_iff_c0_l1 :
    LocallyBoundedLandau u ↔ ContinuousLandauC0 u ∧ ContinuousLandauL1 u := by
  constructor
  · intro hb
    have hg := h.local_upper_of_local_norms hi hb
    exact ⟨(hg.uniform_tails h).continuousC0 h,hg.continuousL1 h⟩
  exact fun ⟨hc,hl⟩ => (h.local_norms_iff_c0_continuous_mass hi hs).mpr ⟨hc,hl.mass⟩

theorem local_norms_iff_tails_mass :
    LocallyBoundedLandau u ↔ UniformLandauTails u ∧ ∀ t, 0 ≤ t → (∫ v, u t v) = 1 := by
  constructor
  · intro hb
    have hg := h.local_upper_of_local_norms hi hb
    exact ⟨hg.uniform_tails h,h.mass_of_local_upper hi hs hg⟩
  exact fun ⟨ht,hm⟩ => local_norms_of_unit_mass (ht.continuousC0 h).ceiling hm

theorem local_norms_iff_tails_continuous_mass :
    LocallyBoundedLandau u ↔ UniformLandauTails u ∧
      ContinuousOn (fun t => ∫ v, u t v) (Ici 0) := by
  constructor
  · intro hb
    exact ⟨(h.local_upper_of_local_norms hi hb).uniform_tails h,
      ((h.local_norms_iff_c0_continuous_mass hi hs).mp hb).2⟩
  exact fun ⟨ht,hm⟩ => h.local_norms_of_continuous_mass hi (ht.continuousC0 h).ceiling hm

end IsClassicalLandauSolution
end FengWangKac
