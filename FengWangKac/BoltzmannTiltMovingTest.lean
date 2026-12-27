import FengWangKac.BoltzmannTiltWindow
import FengWangKac.BoltzmannDriftIntegral

/-! # Bounded time dependent tests and their restrictions to a finite sector -/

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

structure Moving (φ ψ : ℝ → Configuration n → ℝ) (t B : ℝ) : Prop where
  time : 0 ≤ t
  size : 0 ≤ B
  test : ∀ r ∈ Icc (0:ℝ) t, Test (φ r)
  velocity : ∀ r ∈ Icc (0:ℝ) t, Test (ψ r)
  derivative : ∀ r ∈ Icc (0:ℝ) t, ∀ X, HasDerivAt (fun u => φ u X) (ψ r X) r
  bound : ∀ r ∈ Icc (0:ℝ) t, ∀ X, |ψ r X| ≤ B
  start : ∀ X, φ 0 X = 0

theorem Law.moving (h : Law f Q) (hw : Window n L t) :
    ∃ B, Moving (fun r => logChange (n := n) Q (speed n L*r))
      (fun r X => speed n L * growth Q (speed n L*r) X) t B := by
  obtain ⟨B,hB,hu⟩ := h.growth_bounded n
  refine ⟨speed n L * B,hw.time,mul_nonneg hw.forward hB,
    fun r hr => h.change_test (hw.mem hr).1 n,
    fun r hr => (Test.const _).mul (h.growth_test (hw.mem hr).1 n),
    fun r hr X => h.time_deriv (hw.lt hr) X,?_,?_⟩
  · intro r hr X
    rw [abs_mul,abs_of_nonneg hw.forward]
    exact mul_le_mul_of_nonneg_left (hu _ (hw.mem hr) X) hw.forward
  intro X
  rw [mul_zero,change_zero]

def restrictTest (S : Set (Configuration n)) (Φ : Configuration n → ℝ) : State n := by
  classical
  exact if hi : MemLp (S.indicator Φ) 2 then hi.toLp _ else 0

theorem restrictTest_ae (hs : Sector S R) (h : Test Φ) :
    ⇑(restrictTest S Φ) =ᵐ[volume] S.indicator Φ := by
  classical
  obtain ⟨B,hB⟩ := h.bound
  have hv : SectorObservable S Φ := ⟨h.meas,B,fun V _ => hB V⟩
  rw [restrictTest,dif_pos (hv.l2 hs)]
  exact (hv.l2 hs).coeFn_toLp

theorem restrictTest_pairing (hs : Sector S R) (hx : SectorLaw S x₀) (h : Test Φ) :
    ⟪x₀,restrictTest S Φ⟫_ℝ = expectation x₀ Φ := by
  rw [pairing,expectation]
  apply integral_congr_ae
  filter_upwards [restrictTest_ae hs h,hx.truncate Φ] with X he hv
  rw [he,hv]

namespace Moving
variable (h : Moving φ ψ t B)
include h

theorem difference (hr : r ∈ Icc (0:ℝ) t) (hs : s ∈ Icc (0:ℝ) t) (X : Configuration n) :
    |φ r X - φ s X| ≤ B * |r-s| := by
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u => φ u X) (f' := fun u => ψ u X)
      (fun u hu => (h.derivative u hu X).hasDerivWithinAt)
      (fun u hu => (Real.norm_eq_abs _).trans_le (h.bound u hu X)) hs hr

theorem uniform (hr : r ∈ Icc (0:ℝ) t) (X : Configuration n) :
    |φ r X| ≤ B*t := by
  have he := h.difference hr (left_mem_Icc.mpr h.time) X
  rw [h.start,sub_zero,sub_zero,abs_of_nonneg hr.1] at he
  exact he.trans (mul_le_mul_of_nonneg_left hr.2 h.size)

end Moving

end Tilt

end Matching

end FengWangKac.Boltzmann
