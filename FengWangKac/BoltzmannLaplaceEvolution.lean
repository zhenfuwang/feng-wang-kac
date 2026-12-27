import FengWangKac.BoltzmannLaplaceInterchange

/-! # The dual master equation for Laplace transforms -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B : ℝ → ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p q : Pair} {σ τ : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}

def dualCurve (A : Form (State n)) (x : State n) (t : ℝ) (Ξ : Configuration n) :=
  laplaceMean (A.flow t x) Ξ

theorem SectorLaw.dual_continuous (hx : SectorLaw S x) (hs : Sector S R)
    (hn : 2 ≤ n) (hw : W.pair.Bounded L) (Ξ : Configuration n) :
    ContinuousOn (fun s => dualCurve (particleForm hn hw) x s Ξ) (Ici 0) :=
  hx.test_continuous hs hn hw (hs.laplace_test Ξ)

theorem SectorLaw.dual_derivative (hx : SectorLaw S x) (hs : Sector S R)
    (hW : IsMaxwell W g) (hn : 2 ≤ n) (hw : W.pair.Bounded L) (Ξ : Configuration n)
    (ht : 0 < t) :
    let Y := dualCurve (particleForm hn hw) x
    HasDerivAt (fun s => Y s Ξ) (master W (Y t) Ξ) t := by
  intro Y
  have he := (hx.flow hs hn hw ht.le).laplace_master hs hW hw Ξ
  have hd := master_derivative hn hw x (hs.laplace_test Ξ) t
  rw [show master W (Y t) Ξ = _ from he.symm]
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs'
  exact ((hx.flow hs hn hw (le_of_lt hs')).test_eq (laplaceTest Ξ)).symm

theorem SectorLaw.dual_bound (hx : SectorLaw S x) (hs : Sector S R)
    (hn : 2 ≤ n) (hw : W.pair.Bounded L) (Ξ : Configuration n) (ht : 0 ≤ t) :
    dualCurve (particleForm hn hw) x t Ξ ≤ exp (n*R^2+totalKinetic Ξ) :=
  (hx.flow hs hn hw ht).laplace_bound hs Ξ

end FengWangKac.Boltzmann
