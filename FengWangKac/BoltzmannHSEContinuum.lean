import FengWangKac.BoltzmannHSUUpper
import FengWangKac.BoltzmannHSLGaussian
import FengWangKac.BoltzmannSphereContinuum

/-! # Global conservative hard-sphere solutions from the initial envelopes

The uniform upper estimate supplies a common lifetime for restarts. The
late lower estimate and survival then give one Gaussian pair on the
entire half-line. Neither estimate is required as an input.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann.HSE
open HardRelaxation

variable {u u' : ℝ → Velocity → ℝ} {f g : Velocity → ℝ}
variable {c C a A c' C' a' A' K E T S t r D δ : ℝ} {v w : Velocity}


/-- Pointwise solution, conservation, uniform Gaussian bounds and
exponential relaxation to the Maxwellian fixed by the initial moments. -/
structure Solution (f : Velocity → ℝ) (u : ℝ → Velocity → ℝ) (c C a A : ℝ) : Prop where
  initial : u 0 = f
  strips : ∀ T, 0 ≤ T → Strip u T C a (kineticEnergy f)
  gaussian : GaussianBoundsAE u c C a A
  limit : MaxwellianLimit u

namespace Solution

theorem conservative (hu : Solution f u c C a A) : SphereEvolution u (kineticEnergy f) :=
  evolution hu.strips

theorem moments (hu : Solution f u c C a A) (ht : 0 ≤ t) : SameMoments (u t) f := by
  have he := (hu.strips t ht).conserved (right_mem_Icc.mpr ht)
  rwa [hu.initial] at he

theorem unique (hu : Solution f u c C a A) (hu' : Solution f u' c' C' a' A') (ht : 0 ≤ t) :
    u t = u' t :=
  (hu.strips t ht).unique (hu'.strips t ht) (hu.initial.trans hu'.initial.symm)
    (right_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)

theorem admissible (hu : Solution f u c C a A) :
    ∃ s : ℝ, 0 < s ∧ 2*s ≤ 1 ∧ s < a/A := by
  have h : 0 < a/A := div_pos hu.gaussian.decay hu.gaussian.exponent
  refine ⟨min (1/2) (a/A/2),lt_min (by norm_num) (half_pos h),?_,?_⟩
  · linarith only [min_le_left (1/2:ℝ) (a/A/2)]
  exact (min_le_right _ _).trans_lt (half_lt_self h)

end Solution

theorem continuum (hf : TwoGaussians f c C a A) (hm : Measurable f)
    (hp : PositiveDensity f) :
    ∃ u c' C' a' A', Solution f u c' C' a' A' := by
  obtain ⟨C',hC,a',ha,u,hi,hu⟩ := HSU.global_upper hf hm (kinetic_of_density hp hf)
  have hv := evolution hu
  have hl : ∀ᵐ v ∂volume, bell c A v ≤ u 0 v := by
    rw [hi]
    exact ae_of_all _ hf.lower
  obtain ⟨c₁,A₁,he⟩ := HSL.envelopes hv hf.lower_pos hf.exponent hC ha hl
    (fun t ht => ae_of_all _ ((hu t ht).upper _ (right_mem_Icc.mpr ht)))
  have hg := hv.gaussian he
  exact ⟨u,_,C',a',_,hi,hu,hg,limit_ae hg hv.equation⟩

end FengWangKac.Boltzmann.HSE
