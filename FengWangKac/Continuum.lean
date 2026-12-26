import FengWangKac.ContinuumCentering
import FengWangKac.ContinuumCovariance
import FengWangKac.ContinuumPair

/-!
# Uniform unweighted coercivity for the Landau trajectory

At positive times the classical inputs imply the centeredness of the
Maxwellian relative score, its growth and a uniform covariance gap.
The pair estimate then gives one coercivity constant independent of
time. The Coulomb denominator is absent from this estimate.
-/

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace FengWangKac

/-- Uniform unweighted coercivity against the Maxwellian Fisher information. -/
theorem continuum_coercivity (a : InitialBounds) (b : LandauBounds) :
    ∃ c > (0 : ℝ), ∀ u, ClassicalInputs a b u → ∀ t, 0 < t →
      Integrable (continuumFisherDensity (u t)) ∧ Integrable (continuumPairDensity (u t)) ∧
        c * (∫ v, continuumFisherDensity (u t) v) ≤ ∫ z, continuumPairDensity (u t) z := by
  obtain ⟨l,hl,L,hL,hp⟩ := ClassicalInputs.profiles a b
  obtain ⟨c,hc,hg⟩ := Continuum.covariance_gap hl hL
  refine ⟨c,hc,fun u hu t ht => ?_⟩
  have h := hu.continuum_data ht
  have hz := hu.continuum_centered ht
  exact ⟨h.fisher_int,h.difference_int,Continuum.coercivity h hz fun x =>
    hg (u t) (hp u hu t ht.le) x (h.fixed_cross_int x)⟩

/-- Iterated integral version in terms of Euclidean norms and dot products. -/
theorem continuum_coercivity_iterated (a : InitialBounds) (b : LandauBounds) :
    ∃ c > (0 : ℝ), ∀ u, ClassicalInputs a b u → ∀ t, 0 < t →
      let f := u t
      let p := maxwellianScore f
      c * (∫ v, ‖p v‖ ^ 2 * f v) ≤
        ∫ v, ∫ w, (‖v - w‖ ^ 2 * ‖p v - p w‖ ^ 2 - ⟪v - w,p v - p w⟫_ℝ ^ 2) * f v * f w := by
  obtain ⟨c,hc,h⟩ := continuum_coercivity a b
  refine ⟨c,hc,fun u hu t ht => ?_⟩
  obtain ⟨_,hi,he⟩ := h u hu t ht
  rw [Measure.volume_eq_prod] at hi he
  rw [integral_prod _ hi] at he
  simp_rw [continuumPairDensity_eq] at he
  exact he

end FengWangKac
