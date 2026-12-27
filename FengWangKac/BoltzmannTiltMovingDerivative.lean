import FengWangKac.BoltzmannTiltMovingTest
import FengWangKac.BoltzmannSlope

/-! # Differentiating the moving test in the sector Hilbert space -/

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

namespace Moving

variable (h : Moving φ ψ t B) (hs : Sector S R)
include h hs

theorem restricted_bound (hr : r ∈ Icc (0:ℝ) t) :
    ‖restrictTest S (φ r)‖ ≤ ‖hs.constant (B*t)‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [restrictTest_ae hs (h.test r hr),hs.constant_ae (B*t)] with X hv hc
  rw [hv,hc]
  by_cases hx : X ∈ S
  · rw [indicator_of_mem hx,indicator_of_mem hx]
    exact (h.uniform hr X).trans (le_abs_self _)
  simp [hx]

theorem restricted_sub (hr : r ∈ Icc (0:ℝ) t) (hu : s ∈ Icc (0:ℝ) t) :
    ‖restrictTest S (φ r) - restrictTest S (φ s)‖ ≤ |r-s| * ‖hs.constant B‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (restrictTest S (φ r)) (restrictTest S (φ s)),
    restrictTest_ae hs (h.test r hr),restrictTest_ae hs (h.test s hu),hs.constant_ae B]
    with X he hv hw hc
  rw [he,Pi.sub_apply,hv,hw,hc]
  by_cases hx : X ∈ S
  · rw [indicator_of_mem hx,indicator_of_mem hx,indicator_of_mem hx]
    simpa only [Real.norm_eq_abs,mul_comm B,abs_of_nonneg h.size] using h.difference hr hu X
  simp [hx]

theorem restricted_derivative (hr : r ∈ Ioo (0:ℝ) t) :
    HasDerivAt (fun s => restrictTest S (φ s)) (restrictTest S (ψ r)) r := by
  have hu := Ioo_subset_Icc_self hr
  have he : ∀ᶠ s in 𝓝 r, s ∈ Icc (0:ℝ) t := Icc_mem_nhds hr.1 hr.2
  have hy : ∀ᶠ s in 𝓝 r, ⇑(restrictTest S (φ s)) =ᵐ[volume] S.indicator (φ s) :=
    he.mono fun s h' => restrictTest_ae hs (h.test s h')
  refine derivative_L2 (Φ := fun s => S.indicator (φ s)) hy
    (restrictTest_ae hs (h.velocity r hu)) ?_ ?_
    (memLp_indicator_const 2 hs.measurable B (Or.inr hs.finite))
  · refine Eventually.of_forall fun X => ?_
    by_cases hx : X ∈ S
    · simp only [indicator_of_mem hx]
      exact h.derivative r hu X
    simp only [indicator_of_notMem hx]
    exact hasDerivAt_const _ _
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hv hn
  have hp : 0 < |s-r| := abs_pos.mpr (sub_ne_zero.mpr (show s ≠ r from hn))
  refine Eventually.of_forall fun X => ?_
  by_cases hx : X ∈ S
  · simp only [indicator_of_mem hx,slope_def_module,smul_eq_mul,abs_mul,abs_inv]
    rw [inv_mul_le_iff₀ hp,mul_comm |s-r|]
    exact h.difference hv hu X
  simp [hx,slope_def_module]

end Moving

end Tilt

end Matching

end FengWangKac.Boltzmann
