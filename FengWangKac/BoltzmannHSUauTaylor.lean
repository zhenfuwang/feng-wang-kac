import FengWangKac.BoltzmannHSUauPenalty

/-! # Uniform Taylor bounds independent of the smoothed conditional density -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}
variable {J : ℝ} {W' : Rate} {E : Event → ℝ}

open ParticleFI ParticleFI.Marginal KacFisherPropagation
variable {seq : ℕ → Velocity → ℝ} {ρ₀ : ℝ}
variable {U₀ : ∀ k, ℝ → Configuration k → ℝ} {r₁ : ℕ → ℝ}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : ∀ k, Configuration k → ℝ}
variable {F₁ : ℕ → Configuration k → ℝ} {i j₁ : Fin k}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Λ₀ : DeFinetti Y I} {σ : Direction}
variable {P₁ : Configuration (k+1) → ℝ} {i₁ : Fin (k+1)} {V : Configuration k}

variable {Φ₁ Φ₂ Q Z₁ : ℝ → ℝ} {p₀ : Polynomial ℝ}
variable {A₀ : Mixture b γ f I U₀}
variable {τ₀ a₀ a₁ q₀ q₁ r₂ r₃ : ℝ}
theorem active_lip (hl : 0 < τ) (M x z y : ℝ) :
    |active M τ z y - active M τ x y| ≤ τ⁻¹ * |z-x| :=
  (ramp_lip hl _ _).trans (mul_le_mul_of_nonneg_left
    (by simpa only [sub_sub_sub_cancel_right] using clipped_lip M z x) (by positivity))

theorem sensitivity_lip (hM : 0 < M) (hl : 0 < τ) (x z y : ℝ) :
    |sensitivity M τ z y - sensitivity M τ x y| ≤ (τ⁻¹+M⁻¹) * |z-x| := by
  rw [show sensitivity M τ z y - sensitivity M τ x y =
    (active M τ z y - active M τ x y) * gate M z +
      active M τ x y * (gate M z - gate M x) by unfold sensitivity; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (gate_range M z).1,
    abs_of_nonneg (active_range M τ x y).1,add_mul]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (gate_range _ _).2).trans
    (active_lip hl _ _ _ _)) ((mul_le_of_le_one_left (abs_nonneg _) (active_range _ _ _ _).2).trans
    (gate_lip hM _ _))

theorem penalty_lip (M τ x z y : ℝ) :
    ‖penalty M τ z y - penalty M τ x y‖ ≤ ‖z-x‖ := by
  have h := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w _ => (penalty_left M τ w y).hasDerivWithinAt)
    (fun w _ => (Real.norm_of_nonneg (sensitivity_range M τ w y).1).le.trans
      (sensitivity_range M τ w y).2) (mem_univ x) (mem_univ z)
  simpa only [one_mul] using h

theorem penalty_taylor (hM : 0 < M) (hl : 0 < τ) (x z y : ℝ) :
    ‖penalty M τ z y - penalty M τ x y - (z-x) * sensitivity M τ x y‖ ≤
      (τ⁻¹+M⁻¹) * ‖z-x‖ * ‖z-x‖ := by
  let c := sensitivity M τ x y
  let F (w : ℝ) := penalty M τ w y - w*c
  have hd (w : ℝ) : HasDerivAt F (sensitivity M τ w y - c) w := by
    simpa only [one_mul,F] using (penalty_left M τ w y).sub ((hasDerivAt_id' w).mul_const c)
  have he (w : ℝ) (hw : w ∈ Metric.closedBall x ‖z-x‖) :
      ‖sensitivity M τ w y - c‖ ≤ (τ⁻¹+M⁻¹) * ‖z-x‖ := by
    rw [Metric.mem_closedBall,Real.dist_eq] at hw
    rw [Real.norm_eq_abs]
    exact (sensitivity_lip hM hl x w y).trans (mul_le_mul_of_nonneg_left hw (by positivity))
  have hx := Metric.mem_closedBall_self (x := x) (norm_nonneg (z-x))
  have hz : z ∈ Metric.closedBall x ‖z-x‖ := Metric.mem_closedBall.mpr (dist_eq_norm _ _).le
  have h := (convex_closedBall x ‖z-x‖).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w _ => (hd w).hasDerivWithinAt) he hx hz
  rw [show penalty M τ z y - penalty M τ x y - (z-x) * sensitivity M τ x y =
    F z - F x by unfold F c; ring]
  exact h

theorem penalty_slice (M τ x : ℝ) : Continuous (penalty M τ x) :=
  (posPart_cont τ).comp (show Continuous (fun y => clipped M x - y) by fun_prop)

theorem SmoothProbe.penalty_taylor (hp : SmoothProbe ψ K L) (Λ₀ : DeFinetti Y I)
    (hM : 0 < M) (hl : 0 < τ) (x z : ℝ) :
    ‖average Λ₀ ψ (penalty M τ z) - average Λ₀ ψ (penalty M τ x) -
      (z-x) * average Λ₀ ψ (sensitivity M τ x)‖ ≤ (τ⁻¹+M⁻¹) * ‖z-x‖ * ‖z-x‖ := by
  have hi := hp.average_int Λ₀ (penalty_slice M τ z)
  have hj := hp.average_int Λ₀ (penalty_slice M τ x)
  have hk := hp.average_int Λ₀ (sensitivity_slice M τ x)
  rw [← average_scale,average,average,average,← integral_sub hi hj,
    ← integral_sub (hi.sub' hj) (hk.const_mul (z-x))]
  exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun ξ =>
    Comparison.penalty_taylor hM hl x z (scalar ψ (Λ₀.f ξ)))).trans_eq (by simp)

theorem SmoothProbe.penalty_lip (hp : SmoothProbe ψ K L) (Λ₀ : DeFinetti Y I) (M τ x z : ℝ) :
    ‖average Λ₀ ψ (penalty M τ z) - average Λ₀ ψ (penalty M τ x)‖ ≤ ‖z-x‖ :=
  hp.average_diff Λ₀ (penalty_slice _ _ _) (penalty_slice _ _ _) (fun y _ =>
    Comparison.penalty_lip M τ x z y)

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
