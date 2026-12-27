import FengWangKac.BoltzmannTiltMovingDerivative
import FengWangKac.BoltzmannLaplaceInterchange

/-! # The generator term and the explicit time derivative of the moving expectation -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R D K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H P Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}
open Sums Sharp.Rosenthal
variable {M d₀ B₁ θ : ℝ} {F G : Configuration n → ℝ}

namespace Tilt
open Uniformization
variable {W W' W₀ : Rate} {γ ν₀ L₀ L₁ L₂ R₀ C₀ A₀ T₀ : ℝ} {β : ℝ → ℝ}
variable {V : Configuration n} {S : Set (Configuration n)}
variable {p₀ : Pair} {σ ω : Direction} {x₀ : State n}
variable {p₁ p₂ : Pair} {v₀ v₁ v₂ w₀ w₁ w₂ : Velocity} {b₀ : Angular}
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ d₁ d₂ d₃ : ℝ}
open scoped InnerProductSpace NNReal
variable {φ ψ : ℝ → Configuration n → ℝ} {z₀ : State n} {Φ Ψ : Configuration n → ℝ}

theorem fixed_pairing (hs : Sector S R) (hx : SectorLaw S x₀)
    (hn : 2 ≤ n) (hw : W.pair.Bounded D) (hg : Test Φ) (hr : 0 < r) :
    let H := particleForm hn hw
    let y := H.flow r x₀
    ⟪-H.op y,restrictTest S Φ⟫_ℝ = expectation y (master W Φ) := by
  intro H y
  obtain ⟨B,hB⟩ := hg.bound
  have hu : SectorObservable S Φ := ⟨hg.meas,B,fun V _ => hB V⟩
  have hd : HasDerivAt (fun u => ⟪H.flow u x₀,restrictTest S Φ⟫_ℝ)
      ⟪-H.op y,restrictTest S Φ⟫_ℝ r := by
    simpa only [inner_zero_left,inner_zero_right,zero_add,add_zero] using
      (H.derivative x₀ r).inner ℝ (hasDerivAt_const r (restrictTest S Φ))
  have he : HasDerivAt (fun u => ⟪H.flow u x₀,restrictTest S Φ⟫_ℝ)
      (expectation y (master W (S.indicator Φ))) r := by
    refine (master_derivative hn hw x₀ (hu.l2 hs) r).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hr] with s hu'
    have hy := hx.flow hs hn hw (le_of_lt hu')
    exact (restrictTest_pairing hs hy hg).trans (hy.test_eq Φ).symm
  refine (hd.unique he).trans ?_
  apply integral_congr_ae
  filter_upwards [(hx.flow hs hn hw hr.le).support] with V hv
  by_cases hz : y V = 0
  · simp [hz]
  simp only [master,hs.restrict_step (hv hz)]

theorem Moving.pairing_derivative (h : Moving φ ψ t B) (hs : Sector S R)
    (hx : SectorLaw S x₀) (hn : 2 ≤ n) (hw : W.pair.Bounded D) (hr : r ∈ Ioo (0:ℝ) t) :
    let Y := fun u => (particleForm hn hw).flow u x₀
    HasDerivAt (fun u => expectation (Y u) (φ u))
      (expectation (Y r) (master W (φ r)) + expectation (Y r) (ψ r)) r := by
  intro Y
  have hm := Ioo_subset_Icc_self hr
  have hu := hx.flow hs hn hw hr.1.le
  have hd := ((particleForm hn hw).derivative x₀ r).inner ℝ (h.restricted_derivative hs hr)
  rw [restrictTest_pairing hs hu (h.velocity r hm),
    fixed_pairing hs hx hn hw (h.test r hm) hr.1,add_comm] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hr.1 hr.2] with s hv
  exact (restrictTest_pairing hs (hx.flow hs hn hw hv.1) (h.test s hv)).symm

end Tilt

end Matching

end FengWangKac.Boltzmann
