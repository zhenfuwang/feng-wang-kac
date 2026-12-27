import FengWangKac.BoltzmannDecayImpact
import FengWangKac.BoltzmannDecayDraw

/-! # An angular integral over the outgoing partner and a transverse direction -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


namespace Decay
open Sums
open scoped ContDiff
variable {b : Angular} {β : ℝ → ℝ} {γ C D A B K L M R r t s a c T θ l ν : ℝ}
variable {i j k m n : ℕ} {f g h u₀ : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {v w x y z δ η ξ ζ : Velocity} {p q : Pair} {σ : Direction} {W : Rate}
variable {F G H : Pair → ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X Y : Spin} {R₀ D₀ M₀ L₀ K₀ A₀ C₀ : ℝ} {ρ : Measure ℝ}

theorem impact_draw (f : Velocity → ℝ) (v : Velocity) (s : ℝ) (hx : 0 < X.1) :
    impact f v (draw v s X) = spinChange f v s X + spinChange f v (-s) X := by
  rw [← change_formula f v s hx,← change_formula f v (-s) hx,impact,mirrorSum,reflected_draw v s hx]
  rfl

def angularDrift (γ : ℝ) (f : Velocity → ℝ) (v : Velocity) (s : ℝ) :=
  ∫ x, spinChange f v s x + spinChange f v (-s) x ∂spinLaw γ

theorem angle_drift_eq (γ : ℝ) (f : Velocity → ℝ) (v : Velocity) (s : ℝ) :
    (∫ x, impact f v (impactMap v (x,s)) ∂spinLaw γ) = angularDrift γ f v s := by
  refine integral_congr_ae ?_
  filter_upwards [spinLaw_pos γ] with x hx
  exact impact_draw f v s hx

theorem Second.frame (hf : Second (2*k) f L) (hb : b.Folded) (hγ : VerySoft γ)
    (hk : 4 ≤ k) (v : Velocity) :
    Integrable (angularDrift γ f v) (angleMeasure b) ∧
    collision (full b γ) f f v = (1/2:ℝ)*∫ s, angularDrift γ f v s ∂angleMeasure b := by
  have hm := impact_meas hf.continuous v
  have hi := hf.impact_int hb hγ hk v
  have hj := (impact_integrable b γ v hm).mpr hi
  have he := impact_integral b γ v hm
  rw [integral_prod_symm _ hj,integral_prod _ hi] at he
  simp_rw [angle_drift_eq] at he
  have hu := hj.integral_prod_right
  simp_rw [angle_drift_eq] at hu
  refine ⟨hu,?_⟩
  rw [he,collision]
  simp_rw [paired,integral_const_mul]
  rfl

end Decay

end FengWangKac.Boltzmann
