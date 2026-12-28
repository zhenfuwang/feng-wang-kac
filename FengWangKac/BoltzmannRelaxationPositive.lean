import FengWangKac.BoltzmannRelaxationCompact

/-! # A strictly positive lower bound independent of the selected time -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Relaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}
variable {x₀ y₀ x₁ y₁ x₂ y₂ X₀ Y₀ G₁ K₂ a₀ b₀ d₀' δ₀ : ℝ} {i₁ j₁ : ℕ}
variable {seq : ℕ → Velocity → ℝ} {times : ℕ → ℝ}
variable {U₀ : Orthogonal} {κ : Velocity → ℝ} {φ₀ : ℕ → ℕ} {p₀ : Pair} {a₁ a₂ s₁ s₂ : ℝ}

def floor (a R : ℝ) (v : Velocity) :=
  thermalScale a * exp (-(1/(2*a)) * (‖v‖+R)^2)

theorem floor_pos (ha : 0 < a) (R : ℝ) (v : Velocity) : 0 < floor a R v :=
  mul_pos (thermalScale_pos ha) (exp_pos _)

theorem floor_le (ha : 0 < a) (v w : Velocity) (hw : bracket w^3 ≤ R) :
    floor a R v ≤ thermal a w v := by
  have hh : ‖w‖ ≤ bracket w := by
    apply le_of_sq_le_sq _ (bracket_pos _).le
    rw [bracket_sq]
    linarith
  have hm := hh.trans ((le_self_pow₀ (bracket_ge_one w) (by decide : (3:ℕ) ≠ 0)).trans hw)
  have he := (norm_sub_le v w).trans (add_le_add le_rfl hm)
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (pow_le_pow_left₀ (norm_nonneg _) he 2) (neg_nonpos.mpr (by positivity))))
    (thermalScale_pos ha).le

theorem floor_bound (ha : 0 < a) (hr : 0 < R) (v w : Velocity) :
    R * floor a R v ≤ R * thermal a w v + floor a R v * bracket w^3 := by
  have hp := floor_pos ha R v
  rcases le_total (bracket w^3) R with h | h
  · exact (mul_le_mul_of_nonneg_left (floor_le ha v w h) hr.le).trans
      (le_add_of_nonneg_right (mul_nonneg hp.le (pow_nonneg (bracket_pos _).le _)))
  rw [mul_comm R (floor _ _ _)]
  exact (mul_le_mul_of_nonneg_left h hp.le).trans
    (le_add_of_nonneg_left (mul_nonneg hr.le ((thermal_density ha w).pos _).le))

theorem blur_lower (hf : LogSlice f c C a' A L) (ha : 0 < a) (hM : moment 3 f ≤ M)
    (v : Velocity) : floor a (M+1) v ≤ (M+1) * blur a f v := by
  have hr := add_pos_of_nonneg_of_pos ((moment_nonneg hf.density 3).trans hM) zero_lt_one
  let d := floor a (M+1) v
  have hi := hf.density.integrable.const_mul ((M+1)*d)
  have hj := (blur_integrable hf.density ha v).const_mul (M+1)
  have hk := (weight_int hf (by decide : 0 < (3:ℕ))).const_mul d
  have he := integral_mono hi (hj.add hk) (fun w => show (M+1)*d*f w ≤
    (M+1)*(thermal a w v * f w) + d*weight 3 f w from
    (mul_le_mul_of_nonneg_right (floor_bound ha hr v w) (hf.density.pos w).le).trans_eq
      (by unfold d weight; ring))
  simp only [Pi.add_apply] at he
  rw [integral_add hj hk,integral_const_mul,hf.density.mass,integral_const_mul,
    integral_const_mul,← blur_integral hf.density] at he
  change d ≤ _
  unfold moment at hM
  linarith only [he,mul_le_mul_of_nonneg_left hM (show 0 ≤ d from (floor_pos ha _ _).le)]

end Relaxation

end FengWangKac.Boltzmann
