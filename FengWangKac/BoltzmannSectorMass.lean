import FengWangKac.BoltzmannSector
import FengWangKac.BoltzmannInvariantTest
import FengWangKac.BoltzmannSymmetry

/-! # Conserved mass of the bounded-region evolution -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j : Fin n} {W W' : Rate} {L M : ℝ}
variable {F G : Configuration n → ℝ} {x y : State n} {t : ℝ}
variable {b : Angular} {γ ε δ : ℝ}
variable {f : Velocity → ℝ} {a C : ℝ}
variable {S : Set (Configuration n)} {d R : ℝ} {X Y : ℝ → State n}
  {U : ℝ → Configuration n → ℝ}
variable {u : ℝ → Velocity → ℝ} {A : Velocity → ℝ} {k : Fin n}

namespace Sector

theorem mass_pairing (hs : Sector S R) (hx : Band volume S d M x) :
    ⟪x,hs.constant 1⟫_ℝ = ∫ V, x V := by
  rw [pairing]
  apply integral_congr_ae
  filter_upwards [hs.constant_ae 1,hx.bounds] with V hv hw
  by_cases h : V ∈ S
  · rw [hv,indicator_of_mem h,mul_one]
  simp [hw.2 h]

theorem flow_mass (hs : Sector S R) (hn : 2 ≤ n) (hw : W.pair.Bounded L)
    (hx : Band volume S d M x) (ht : 0 ≤ t) :
    (∫ V, (particleForm hn hw).flow t x V) = ∫ V, x V := by
  rw [← hs.mass_pairing (hs.flow_band hn hw hx ht),← hs.mass_pairing hx]
  exact Form.conserved_inner (hs.energy_zero hn hw 1) ht x

theorem flow_local (hs : Sector S R) (hn : 2 ≤ n) (hw : W.pair.Bounded L)
    (hx : Band volume S d M x) (ht : 0 < t) :
    ∀ᶠ s in 𝓝 t, Band volume S d M ((particleForm hn hw).flow s x) ∧
      (∫ V, (particleForm hn hw).flow s x V) = ∫ V, (particleForm hn hw).flow t x V := by
  filter_upwards [lt_mem_nhds ht] with s h
  exact ⟨hs.flow_band hn hw hx h.le,(hs.flow_mass hn hw hx h.le).trans
    (hs.flow_mass hn hw hx ht.le).symm⟩

end Sector
end FengWangKac.Boltzmann
