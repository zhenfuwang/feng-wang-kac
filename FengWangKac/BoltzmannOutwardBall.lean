import FengWangKac.BoltzmannNearGain

/-! # An outward ball on which relative speed does not decrease -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}

open Metric

theorem outward_ball (hr : 0 ≤ r) (v w : Velocity) :
    ∃ y : Velocity, ∀ z ∈ closedBall y (r/2), ‖z-w‖ ≤ r ∧ speed (v,w) ≤ speed (v,z) := by
  let e : Velocity := incoming (v,w)
  let y := w - (r/2) • e
  have he : ‖e‖ = 1 := unit_norm _
  have hy : ‖y-w‖ = r/2 := by
    rw [show y-w = -((r/2) • e) by unfold y; abel,norm_neg,norm_smul,he,mul_one,
      Real.norm_of_nonneg (by positivity)]
  have hx : ‖v-y‖ = speed (v,w)+r/2 := by
    have hs : speed (v,w) • e = v-w := relative_eq _
    have hp := speed_nonneg (v,w)
    rw [show v-y = (speed (v,w)+r/2) • e by rw [add_smul,hs]; unfold y; abel,
      norm_smul,he,mul_one,Real.norm_of_nonneg (by positivity)]
  refine ⟨y,fun z hz => ?_⟩
  rw [mem_closedBall,dist_eq_norm] at hz
  refine ⟨by linarith only [norm_sub_le_norm_sub_add_norm_sub z y w,hz,hy],?_⟩
  change ‖v-w‖ ≤ ‖v-z‖
  change ‖v-y‖ = ‖v-w‖+r/2 at hx
  linarith only [hx,hz,norm_sub_le_norm_sub_add_norm_sub v z y]

theorem volume_velocity_ball (v : Velocity) (hr : 0 ≤ r) :
    volume.real (closedBall v r) = (π * 4 / 3) * r^3 := by
  rw [Measure.real,EuclideanSpace.volume_closedBall_fin_three,ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal hr,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ π * 4 / 3)]
  ring

def localGainFactor (γ L : ℝ) := (6/π)*nearFactor γ L

theorem localGainFactor_pos (γ L : ℝ) : 0 < localGainFactor γ L :=
  mul_pos (by positivity) (nearFactor_pos _ _)

theorem LogSlice.local_gain (h : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ θ l D) (hR : 1 ≤ R)
    (he : energy (v,w) ≤ R^2) (ε : ℝ) :
    averagedGain (largeCut b γ ε) f (v,w) ≤
      localGainFactor γ L * R^3 * gainMarginal (largeCut b γ ε) f v := by
  have hr := one_pos.trans_le hR
  obtain ⟨y,hy⟩ := outward_ball (inv_nonneg.mpr hr.le) v w
  let U := closedBall y (R⁻¹/2)
  let W := largeCut b γ ε
  let H (z : Velocity) := averagedGain W f (v,z)
  have hi : Integrable H := h.gain_row (largeCut_bounded hb hγ ε) v
  have hu : volume U ≠ ⊤ := measure_closedBall_lt_top.ne
  have hx : (∫ _ in U, H w) ≤ ∫ z, nearFactor γ L * H z := by
    refine le_trans ?_ (setIntegral_le_integral (s := U) (hi.const_mul (nearFactor γ L))
      (ae_of_all _ fun z => mul_nonneg (nearFactor_pos _ _).le (averagedGain_nonneg _ h.density _)))
    refine setIntegral_mono_ae_restrict (integrableOn_const hu) (hi.const_mul _).integrableOn ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
    exact h.near_gain hγ hb hR he (hy z hz).1 (hy z hz).2 ε
  rw [setIntegral_const,smul_eq_mul,integral_const_mul] at hx
  have hv : volume.real U = π/6 / R^3 := by
    rw [volume_velocity_ball y (by positivity)]
    field_simp
    ring
  rw [hv] at hx
  change H w ≤ localGainFactor γ L * R^3 * ∫ z, H z
  refine le_trans (le_of_eq ?_) (le_trans
    (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 6/π * R^3)) (le_of_eq ?_))
  · field_simp
  unfold localGainFactor
  ring

end FengWangKac.Boltzmann
