import FengWangKac.SharpLowerConservation
import FengWangKac.SharpSmoothLocalRate

/-! # Identification of the one- and many-label test gaps -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace FengWangKac.Sharp.Lower

variable {n k : ℕ} {F G X Y : Configuration n → ℝ} {a B C D M : ℝ}
open Rosenthal Ghost
variable {r : ℕ} {p l L : ℝ} {f : Velocity → ℝ}
open DualFlux
variable {A : Velocity →L[ℝ] Velocity}
variable {d c : ℝ} {P : ℝ → Configuration n → ℝ} {t T : ℝ} {u : ℝ → Velocity → ℝ}

/-- The estimates used at a single time, with constants uniform in the number of particles. -/
structure Bounds (l L D p M : ℝ) (F : Configuration n → ℝ) (f : Velocity → ℝ) : Prop where
  profile : GaussianProfile l L f
  cont : Continuous f
  centered : (∫ v, f v • v) = 0
  law : TransferLaw F f
  rate : LocalRate D F f
  power : Integrable (powerDensity F (tensorDensity f) p)
  cost : (∫ V, powerDensity F (tensorDensity f) p V) ≤ M

namespace Bounds

variable (h : Bounds l L D p M F f)

include h

theorem marginal_power (hp : 1 < p) (hkn : k ≤ n) :
    Integrable (powerDensity (marginalDensity hkn F) (tensorDensity f) p) ∧
    (∫ V, powerDensity (marginalDensity hkn F) (tensorDensity f) p V) ≤ M := by
  obtain ⟨hi,hb⟩ := power_marginal h.law.pair h.profile.toPositiveDensity hkn hp.le h.power
  exact ⟨hi,hb.trans h.cost⟩

theorem diagonal_gap (hl : 0 < l) (hL : 0 < L) (hc : Covariances A F d c)
    (hkn : k ≤ n) (i : Fin k) :
    gap (marginalDensity hkn F) (tensorDensity f) (diagonal A i) = d - sigma A f := by
  let e := Fin.castLEEmb hkn
  obtain ⟨he,he'⟩ := marginal_test h.profile.toPositiveDensity h.law.pair
    h.law.exchangeable hkn e (continuous_diagonal A i).measurable
  have hi := he.mp (hc.finite.cov_integrable A (e i) (e i))
  have hj := (finite_product hl hL (Fin.pos i) h.profile h.cont).cov_integrable A i i
  rw [gap_eq hi hj,← he']
  exact congrArg₂ (· - ·) (hc.diag (e i)) (cov_product_diag h.profile.toPositiveDensity A i)

theorem cross_gap (hl : 0 < l) (hL : 0 < L) (hc : Covariances A F d c)
    (hkn : k ≤ n) (i : Fin k) :
    gap (marginalDensity hkn F) (tensorDensity f) (cross A i) = ((k:ℝ)-1)*c := by
  let e := Fin.castLEEmb hkn
  obtain ⟨he,he'⟩ := marginal_test h.profile.toPositiveDensity h.law.pair
    h.law.exchangeable hkn e (continuous_cross A i).measurable
  obtain ⟨hi,hi'⟩ := hc.cross_mean e i
  obtain ⟨hj,hj'⟩ := (product_covariances hl hL (Fin.pos i) h.profile h.cont h.centered A).cross_mean
    (Function.Embedding.refl _) i
  have hz : (∫ V, tensorDensity f V * cross A i V) = 0 := hj'.trans (mul_zero _)
  rw [gap_eq (he.mp hi) hj,← he',hi',hz,sub_zero]

end Bounds

end FengWangKac.Sharp.Lower
