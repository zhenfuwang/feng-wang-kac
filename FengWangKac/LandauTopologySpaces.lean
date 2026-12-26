import FengWangKac.LandauTopologyMass
import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-!
# The two continuity classes for Landau densities

We use the usual Banach spaces of continuous functions vanishing at
infinity and integrable functions. A representative in the first space
agrees with the density pointwise. In the second space the equality
holds almost everywhere at each fixed time.
-/

noncomputable section
open Real Set MeasureTheory Filter Metric
open scoped Topology ZeroAtInfty

namespace FengWangKac

def ContinuousLandauC0 (u : ℝ → Velocity → ℝ) : Prop :=
  ∃ g : ℝ → C₀(Velocity, ℝ), ContinuousOn g (Ici 0) ∧
    ∀ t, 0 ≤ t → ∀ v, g t v = u t v

def ContinuousLandauL1 (u : ℝ → Velocity → ℝ) : Prop :=
  ∃ g : ℝ → (Velocity →₁[volume] ℝ), ContinuousOn g (Ici 0) ∧
    ∀ t, 0 ≤ t → ⇑(g t) =ᵐ[volume] u t

def UniformLandauTails (u : ℝ → Velocity → ℝ) : Prop :=
  ∀ T : ℝ, 0 < T → ∀ ε : ℝ, 0 < ε → ∃ R : ℝ,
    ∀ t ∈ Icc 0 T, ∀ v, R ≤ ‖v‖ → |u t v| ≤ ε

variable {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}

theorem ContinuousLandauC0.ceiling (hu : ContinuousLandauC0 u) : LocalLandauCeiling u := by
  obtain ⟨g,hg,he⟩ := hu
  intro T _
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn
    (hg.mono fun _ ht => ht.1)
  refine ⟨K,?_⟩
  intro t ht v
  rw [← he t ht.1 v]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  exact ((g t).toBCF.norm_coe_le_norm v).trans
    (ZeroAtInftyContinuousMap.norm_toBCF_eq_norm.le.trans (hK _ ht))

theorem ContinuousLandauL1.mass (hu : ContinuousLandauL1 u) :
    ContinuousOn (fun t => ∫ v, u t v) (Ici 0) := by
  obtain ⟨g,hg,he⟩ := hu
  have hm : Continuous (fun p : Velocity →₁[volume] ℝ => ∫ v, p v) := continuous_integral
  exact (hm.comp_continuousOn hg).congr (fun t ht => integral_congr_ae (he _ ht).symm)

theorem ContinuousLandauL1.integrable (hu : ContinuousLandauL1 u) (t : ℝ) (ht : 0 ≤ t) :
    Integrable (u t) := by
  obtain ⟨g,_,he⟩ := hu
  exact (L1.integrable_coeFn (g t)).congr (he _ ht)

namespace LandauTopology

theorem continuous_Ici {E : Type*} [TopologicalSpace E] {g : ℝ → E}
    (h : ∀ T, 0 < T → ContinuousOn g (Icc 0 T)) : ContinuousOn g (Ici 0) := by
  intro t ht
  have ht' : t < t+1 := lt_add_one _
  refine (h _ (lt_of_le_of_lt ht ht') t ⟨ht,ht'.le⟩).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht')]
    with s hs hs'
  exact ⟨hs,hs'.le⟩

theorem continuous_slice (h : IsClassicalLandauSolution u σ) (t) (ht : 0 ≤ t) :
    Continuous (u t) :=
  h.continuous.comp_continuous (continuous_const.prodMk continuous_id)
    (fun _ => ⟨ht,mem_univ _⟩)

end LandauTopology

theorem UniformLandauTails.continuousC0 (hu : UniformLandauTails u)
    (h : IsClassicalLandauSolution u σ) : ContinuousLandauC0 u := by
  have hz (t : ℝ) (ht : 0 ≤ t) : Tendsto (u t) (cocompact Velocity) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨R,hR⟩ := hu (t+1) (by linarith) (ε/2) (half_pos hε)
    filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop R)] with v hv
    rw [Real.dist_eq,sub_zero]
    exact (hR t ⟨ht,(lt_add_one _).le⟩ v hv).trans_lt (half_lt_self hε)
  let g (t : ℝ) : C₀(Velocity, ℝ) :=
    ⟨⟨u (max t 0),LandauTopology.continuous_slice h _ (le_max_right _ _)⟩,
      hz _ (le_max_right _ _)⟩
  have he (t) (ht : 0 ≤ t) (v) : g t v = u t v := by
    change u (max t 0) v = _
    rw [max_eq_left ht]
  refine ⟨g,LandauTopology.continuous_Ici ?_,he⟩
  intro T hT
  refine Metric.continuousOn_iff.mpr ?_
  intro t ht ε hε
  obtain ⟨R,hR⟩ := hu T hT (ε/4) (by positivity)
  have hk := (isCompact_Icc (a := (0:ℝ)) (b := T)).prod (isCompact_closedBall (0 : Velocity) R)
  have hf := hk.uniformContinuousOn_of_continuous
    (h.continuous.mono fun _ hx => ⟨hx.1.1,mem_univ _⟩)
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp hf (ε/2) (half_pos hε)
  refine ⟨δ,hδ,?_⟩
  intro s hs hst
  rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist]
  refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (half_pos hε).le).mpr ?_)
    (half_lt_self hε)
  intro v
  change dist (g s v) (g t v) ≤ ε/2
  rw [he s hs.1,he t ht.1]
  rcases le_total R ‖v‖ with hv | hv
  · rw [Real.dist_eq]
    exact (abs_sub _ _).trans ((add_le_add (hR _ hs v hv) (hR _ ht v hv)).trans_eq (by ring))
  have hx : v ∈ closedBall (0 : Velocity) R := by simpa using hv
  exact (hd (s,v) ⟨hs,hx⟩ (t,v) ⟨ht,hx⟩ (by simpa [Prod.dist_eq] using hst)).le

/-- A compact time interval has a compact image in the uniform norm.
A finite cover by uniform balls yields a single radius for all times. -/
theorem ContinuousLandauC0.uniform_tails (hu : ContinuousLandauC0 u) : UniformLandauTails u := by
  obtain ⟨g,hg,he⟩ := hu
  intro T _ ε hε
  have hk := (isCompact_Icc (a := (0:ℝ)) (b := T)).image_of_continuousOn
    (hg.mono fun _ ht => ht.1)
  obtain ⟨F,_,hf,hb⟩ := hk.finite_cover_balls (half_pos hε)
  have ht : ∀ᶠ v in cocompact Velocity, ∀ f ∈ F, dist (f v) 0 < ε/2 :=
    (eventually_all_finite hf).mpr fun f _ =>
      Metric.tendsto_nhds.mp (zero_at_infty f) _ (half_pos hε)
  obtain ⟨r,hr⟩ := (Metric.mem_cocompact_iff_closedBall_compl_subset (0 : Velocity)).mp ht
  refine ⟨r+1,?_⟩
  intro t hT v hv
  obtain ⟨f,hf,hball⟩ := mem_iUnion₂.mp (hb (mem_image_of_mem g hT))
  have hx : v ∈ (closedBall (0 : Velocity) r)ᶜ := by
    rw [mem_compl_iff,mem_closedBall,dist_zero_right]
    linarith
  have h₁ : dist (f v) 0 < ε/2 := hr hx f hf
  have h₂ : dist (g t v) (f v) ≤ ε/2 := by
    have hle : dist (g t) f ≤ ε/2 := (mem_ball.mp hball).le
    rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist] at hle
    exact (BoundedContinuousFunction.dist_coe_le_dist v).trans hle
  rw [← he t hT.1 v,← Real.norm_eq_abs,← dist_zero_right]
  exact (dist_triangle _ (f v) _).trans ((add_le_add h₂ h₁.le).trans_eq (add_halves ε))

theorem IsClassicalLandauSolution.continuous_c0_iff_tails (h : IsClassicalLandauSolution u σ) :
    ContinuousLandauC0 u ↔ UniformLandauTails u :=
  ⟨fun hc => hc.uniform_tails,fun ht => ht.continuousC0 h⟩

end FengWangKac
