import FengWangKac.ParticleCalculus

/-!
# Spatial tests away from coincidences

The Kac operator preserves smooth compact tests supported on the open set
of configurations with distinct velocities. In particular the expectation
of the generator can itself be used as a weak observable.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace

namespace FengWangKac

variable {N : ℕ} {φ : Configuration N → ℝ} {X : Configuration N → Velocity}
  {V : Configuration N}

theorem particleGradient_zero_outside (h : V ∉ tsupport φ) (i : Fin N) :
    particleGradient φ i V = 0 := by
  rw [particleGradient_eq (HasFDerivAt.of_notMem_tsupport ℝ h).differentiableAt,
    fderiv_of_notMem_tsupport ℝ h]
  simp

theorem particleDivergence_zero_outside (h : V ∉ tsupport X) (i : Fin N) :
    particleDivergence X i V = 0 := by
  refine Finset.sum_eq_zero fun k _ => ?_
  have hk : V ∉ tsupport (fun W => X W k) := by
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with W hW
    simp [hW]
  rw [particleGradient_zero_outside hk]
  rfl

theorem tsupport_kacPairFlux_subset (φ : Configuration N → ℝ) (i j : Fin N) :
    tsupport (kacPairFlux φ i j) ⊆ tsupport φ := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro W hW
  by_contra h
  apply hW
  simp [kacPairFlux, particleGradient_zero_outside h, coulomb]

theorem kacGenerator_zero_outside (h : V ∉ tsupport φ) : kacGenerator φ V = 0 := by
  have hp (i j : Fin N) : V ∉ tsupport (kacPairFlux φ i j) :=
    fun h' => h (tsupport_kacPairFlux_subset _ _ _ h')
  simp [kacGenerator, particleDivergence_zero_outside (hp _ _)]

theorem compact_kacGenerator (hk : HasCompactSupport φ) : HasCompactSupport (kacGenerator φ) :=
  HasCompactSupport.of_support_subset_isCompact hk
    (fun _ h => by_contra fun h' => h (kacGenerator_zero_outside h'))

theorem contDiff_kacPairFlux (hφ : ContDiff ℝ ∞ φ)
    (hs : ∀ W ∈ tsupport φ, Function.Injective W) {i j : Fin N} (hij : i ≠ j) :
    ContDiff ℝ ∞ (kacPairFlux φ i j) := by
  rw [contDiff_iff_contDiffAt]
  intro W
  by_cases h : W ∈ tsupport φ
  · have hz : ContDiffAt ℝ ∞ (fun Y : Configuration N => Y i - Y j) W :=
      ((contDiff_apply ℝ Velocity i).sub (contDiff_apply ℝ Velocity j)).contDiffAt
    have hg := ((contDiff_particleGradient hφ i).sub
      (contDiff_particleGradient hφ j)).contDiffAt (x := W)
    have hz₀ := sub_ne_zero.mpr ((hs W h).ne hij)
    have hn := hz.norm ℝ hz₀
    have hn₀ := norm_ne_zero_iff.mpr hz₀
    exact (hn.inv hn₀).smul
      (hg.sub (((hz.inner ℝ hg).div (hn.pow 2) (pow_ne_zero 2 hn₀)).smul hz))
  · have h' : W ∉ tsupport (kacPairFlux φ i j) :=
      fun hw => h (tsupport_kacPairFlux_subset _ _ _ hw)
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp h')

theorem contDiff_kacGenerator (hφ : ContDiff ℝ ∞ φ)
    (hs : ∀ W ∈ tsupport φ, Function.Injective W) :
    ContDiff ℝ ∞ (kacGenerator φ) := by
  apply ContDiff.div_const
  refine ContDiff.sum fun i _ => ContDiff.sum fun j hj => ?_
  have hc := contDiff_kacPairFlux hφ hs (Finset.mem_Ioi.mp hj).ne
  exact (contDiff_particleDivergence hc i).sub (contDiff_particleDivergence hc j)

end FengWangKac
