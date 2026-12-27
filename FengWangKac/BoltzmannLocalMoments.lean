import FengWangKac.BoltzmannGridInvariant
import FengWangKac.BoltzmannMomentumLimit
import FengWangKac.BoltzmannSoftTheorem
import FengWangKac.BoltzmannLaplaceSlope

/-! # Mass, momentum, energy and two-sided Maxwellian bounds of the limiting density -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Boltzmann

variable {b : Angular} {ε γ ν θ s t r c a L C T R m M : ℝ}
variable {σ τ ω e d : Direction} {v w y z : Velocity} {p : Pair}
variable {f g h : Velocity → ℝ} {β : ℝ → ℝ}

open Sums Higher HigherBernstein Bernstein
open scoped ContDiff

variable {P A B : Velocity → ℝ} {I J K : Word} {i j : Fin 3}
variable {n k : ℕ} {x : Spin} {L₀ K₀ Λ : ℝ}
variable {ρ : Measure ℝ} {δ : ℝ}

structure SameMoments (g f : Velocity → ℝ) : Prop where
  mass : (∫ v, g v) = ∫ v, f v
  momentum : ∀ ξ : Velocity, (∫ v, ⟪v,ξ⟫_ℝ * g v) = ∫ v, ⟪v,ξ⟫_ℝ * f v
  energy : (∫ v, ‖v‖^2 * g v) = ∫ v, ‖v‖^2 * f v

theorem relativeProfile_dressed (ha : 0 < a) (h : Velocity → ℝ) :
    relativeProfile a (dressed a h) = h := by
  funext v
  rw [relativeProfile,dressed,mul_div_cancel_left₀ _ ((thermal_density ha 0).pos v).ne']

namespace LocalData.ApproxLimit

variable {D : LocalData b γ a f} (U : D.ApproxLimit)

def density (t : ℝ) := dressed a (U.H t)

@[simp] theorem density_zero : U.density 0 = dressed a f := by rw [density,U.initial]

theorem moments (ht : t ∈ Icc 0 D.T) : SameMoments (U.density t) (dressed a f) := by
  have ha := D.gaussian.base.temperature
  have hd := thermal_density ha 0
  have he : HasEnergy (thermalLaw ha) := (thermal_proxy ha).integrable_energy
  constructor
  · have hi : Integrable (fun v => (1:ℝ)*thermal a 0 v) := hd.integrable.const_mul _
    simpa only [one_mul,density] using U.invariant ht (φ := fun _ => 1) (fun _ _ => rfl)
      measurable_const hi
  · intro ξ
    refine U.invariant ht (φ := fun v => ⟪v,ξ⟫_ℝ) ?_ (by fun_prop)
      ((velocityLaw_integrable hd).mp (he.first.inner_const (𝕜 := ℝ) ξ))
    intro p σ
    rw [← inner_add_left,← inner_add_left,momentum]
  · exact U.invariant ht (φ := fun v => ‖v‖^2) energy_outgoing (by fun_prop)
      ((velocityLaw_integrable hd).mp he)

theorem slice (hm : ∫ v, dressed a f v = 1) (ht : t ∈ Icc 0 D.T) :
    RegularSlice (U.density t) a D.m (9*D.L) := by
  have ha := D.gaussian.base.temperature
  refine ⟨ha,D.floor_pos,(U.moments ht).mass.trans hm,?_,?_⟩
  · rw [density,relativeProfile_dressed ha]
    exact U.lower ht
  rw [density,relativeProfile_dressed ha]
  exact U.test ht

end LocalData.ApproxLimit

end FengWangKac.Boltzmann
