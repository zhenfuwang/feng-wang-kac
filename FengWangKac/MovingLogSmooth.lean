import FengWangKac.MovingTestTimeData

/-!
# Smoothness of the moving logarithmic product test

On the open positive-time half-space, derivatives in time and velocity
are restrictions of the total derivative to the corresponding factors.
Only continuity of the density and its positivity are used at time zero.
-/

noncomputable section
open Set Real InnerProductSpace
open scoped ContDiff

namespace FengWangKac

variable {N : ℕ} {u : ℝ → Velocity → ℝ} {t : ℝ}

private theorem smooth_slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ × E → ℝ} (hg : ContDiffOn ℝ ∞ g (Ioi 0 ×ˢ univ)) (ht : 0 < t) :
    ContDiff ℝ ∞ (fun x => g (t,x)) :=
  contDiffOn_univ.mp (hg.comp (contDiff_prodMk_right t).contDiffOn fun _ _ => ⟨ht, mem_univ _⟩)

theorem smooth_density_slice (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (ht : 0 < t) : ContDiff ℝ ∞ (u t) :=
  smooth_slice hu ht

/-- Time continuity of the one-particle logarithmic gradient. -/
theorem continuousOn_logGradient (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hp : ∀ t, 0 ≤ t → ∀ v, 0 < u t v) (v : Velocity) :
    ContinuousOn (fun t => logGradient (u t) v) (Ioi 0) := by
  let g := fun z : ℝ × Velocity => log (u z.1 z.2)
  have hg : ContDiffOn ℝ ∞ g (Ioi 0 ×ˢ univ) :=
    hu.log fun z hz => (hp z.1 (le_of_lt hz.1) z.2).ne'
  let i := ContinuousLinearMap.inr ℝ ℝ Velocity
  have he (t : ℝ) (ht : 0 < t) :
      fderiv ℝ (logDensity (u t)) v = (fderiv ℝ g (t,v)).comp i := by
    have hd := (hg.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
      (show (t,v) ∈ Ioi 0 ×ˢ (univ : Set Velocity) from ⟨ht,mem_univ _⟩))).differentiableAt
        (by simp)
    have hi : HasFDerivAt (fun w : Velocity => (t,w)) i v :=
      (hasFDerivAt_const t v).prodMk (hasFDerivAt_id v)
    exact (hd.hasFDerivAt.comp v hi).fderiv
  have hc : ContinuousOn (fun t => fderiv ℝ g (t,v)) (Ioi 0) :=
    (hg.continuousOn_fderiv_of_isOpen (isOpen_Ioi.prod isOpen_univ) (by simp)).comp
      (continuous_id.prodMk continuous_const).continuousOn fun _ ht => ⟨ht,mem_univ _⟩
  have hsp : ContinuousOn (fun t => fderiv ℝ (logDensity (u t)) v) (Ioi 0) :=
    (hc.clm_comp (continuousOn_const (c := i))).congr fun t ht => he t ht
  exact (toDual ℝ Velocity).symm.continuous.comp_continuousOn hsp

theorem contDiffOn_logTensor (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hp : ∀ t, 0 ≤ t → ∀ v, 0 < u t v) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Configuration N => logTensor (u z.1) z.2) (Ioi 0 ×ˢ univ) := by
  have hi (i : Fin N) : ContDiffOn ℝ ∞
      (fun z : ℝ × Configuration N => u z.1 (z.2 i)) (Ioi 0 ×ˢ univ) := by
    have hh : ContDiff ℝ ∞ (fun z : ℝ × Configuration N => (z.1, z.2 i)) := by fun_prop
    exact hu.comp hh.contDiffOn fun z hz => ⟨hz.1, mem_univ _⟩
  have hprod : ContDiffOn ℝ ∞
      (fun z : ℝ × Configuration N => tensorDensity (u z.1) z.2) (Ioi 0 ×ˢ univ) :=
    contDiffOn_prod fun i _ => hi i
  exact hprod.log fun z hz => (tensorDensity_pos (hp z.1 (le_of_lt hz.1)) z.2).ne'

theorem smooth_logTensor (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hp : ∀ t, 0 ≤ t → ∀ v, 0 < u t v) (ht : 0 < t) :
    ContDiff ℝ ∞ (logTensor (N := N) (u t)) :=
  smooth_slice (contDiffOn_logTensor hu hp) ht

theorem contDiffOn_logTensor_rate (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hp : ∀ t, 0 ≤ t → ∀ v, 0 < u t v) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Configuration N =>
      testTimeDerivative (fun r => logTensor (u r)) z.1 z.2) (Ioi 0 ×ˢ univ) := by
  let g := fun z : ℝ × Configuration N => logTensor (u z.1) z.2
  have hg : ContDiffOn ℝ ∞ g (Ioi 0 ×ˢ univ) := contDiffOn_logTensor hu hp
  have ho : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set (Configuration N))) :=
    isOpen_Ioi.prod isOpen_univ
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ g) (Ioi 0 ×ˢ univ) := hg.fderiv_of_isOpen ho (by simp)
  refine (hd.clm_apply (contDiffOn_const (c := ((1 : ℝ), (0 : Configuration N))))).congr ?_
  intro z hz
  have h := (hg.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
  exact (h.hasFDerivAt.comp_hasDerivAt z.1
    ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2))).deriv

theorem smooth_logTensor_rate (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hp : ∀ t, 0 ≤ t → ∀ v, 0 < u t v) (ht : 0 < t) :
    ContDiff ℝ ∞ (testTimeDerivative (fun r => logTensor (N := N) (u r)) t) :=
  smooth_slice (contDiffOn_logTensor_rate hu hp) ht

private theorem continuousOn_time_slice {E : Type} [TopologicalSpace E] {g : ℝ × E → ℝ}
    (hg : ContinuousOn g (Ioi 0 ×ˢ univ)) (x : E) : ContinuousOn (fun t => g (t,x)) (Ioi 0) :=
  hg.comp (continuous_id.prodMk (continuous_const (y := x))).continuousOn fun _ ht => ⟨ht,mem_univ _⟩

theorem continuousOn_logTensor_rate (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hp : ∀ t, 0 ≤ t → ∀ v, 0 < u t v) (V : Configuration N) :
    ContinuousOn (fun t => testTimeDerivative (fun r => logTensor (u r)) t V) (Ioi 0) :=
  continuousOn_time_slice (contDiffOn_logTensor_rate (N := N) hu hp).continuousOn V

theorem continuousOn_logTensor (ht : ∀ v, ContinuousOn (fun t => u t v) (Ici 0))
    (hp : ∀ t, 0 ≤ t → ∀ v, 0 < u t v) (V : Configuration N) :
    ContinuousOn (fun t => logTensor (u t) V) (Ici 0) := by
  have hc : ContinuousOn (fun t => tensorDensity (u t) V) (Ici 0) :=
    continuousOn_finset_prod _ fun i _ => ht (V i)
  exact hc.log fun t h => (tensorDensity_pos (hp t h) V).ne'

end FengWangKac
