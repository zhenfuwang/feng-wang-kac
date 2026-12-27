import FengWangKac.BoltzmannLogControl

/-! # First-order and quadratic logarithmic estimates along incoming and outgoing segments -/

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
open scoped ContDiff

namespace LogControl

theorem increment (h : LogControl f L) (hR : 1 ≤ R) (hv : v ∈ energyBall R)
    (hw : w ∈ energyBall R) :
    |logDensity f v - logDensity f w| ≤ L * √R * ‖v-w‖ := by
  rw [← Real.norm_eq_abs]
  refine (energyBall_convex hR).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => h.diff z) (fun z hz => (h.first z).trans ?_) hw hv
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hz) h.nonneg

theorem remainder (h : LogControl f L) (hR : 1 ≤ R) (hv : v ∈ energyBall R)
    (hw : w ∈ energyBall R) :
    |logDensity f v - logDensity f w - fderiv ℝ (logDensity f) w (v-w)| ≤
      L * R * ‖v-w‖^2 := by
  have hc := (energyBall_convex hR).inter (convex_closedBall w ‖v-w‖)
  have hv' : v ∈ Metric.closedBall w ‖v-w‖ := by rw [Metric.mem_closedBall,dist_eq_norm]
  have hw' := Metric.mem_closedBall_self (x := w) (norm_nonneg (v-w))
  rw [← Real.norm_eq_abs,sq,← mul_assoc]
  refine hc.norm_image_sub_le_of_norm_fderiv_le' (fun z _ => h.diff z)
    (fun z hz => (h.variation R hR z hz.1 w hw).trans ?_) ⟨hw,hw'⟩ ⟨hv,hv'⟩
  exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp hz.2)
    (mul_nonneg h.nonneg (zero_le_one.trans hR))

end LogControl

theorem shifted_left (p : Pair) (σ : Direction) :
    p.1 + shift p σ ∈ energyBall (pairSize p) := by
  have he := pairSize_left (outgoing p σ)
  rw [pairSize_outgoing,outgoing_shift] at he
  exact he

theorem shifted_right (p : Pair) (σ : Direction) :
    p.2 - shift p σ ∈ energyBall (pairSize p) := by
  have he := pairSize_right (outgoing p σ)
  rw [pairSize_outgoing,outgoing_shift] at he
  exact he

theorem logIncrement_eq (hf : PositiveDensity f) (p : Pair) (σ : Direction) :
    logIncrement f p σ =
      logDensity f (p.1 + shift p σ) - logDensity f p.1 +
      (logDensity f (p.2 - shift p σ) - logDensity f p.2) := by
  rw [logIncrement,gainRatio,Real.log_div (product_pos hf _).ne' (product_pos hf _).ne']
  simp only [after,before,outgoing_shift,product,Real.log_mul (hf.pos _).ne' (hf.pos _).ne',
    logDensity]
  ring

end FengWangKac.Boltzmann
