import FengWangKac.BoltzmannAppendixRayZero

/-! # Uniform integrable bounds for first derivatives with and without transport -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
namespace Transport
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}
variable {V₁ V₂ V₃ X₀ : Velocity} {F₀ F₁ F₂ : Frame} {x₁ x₂ z₀ : Spin} {r₁ r₂ α₁ α₂ N : ℝ}
variable {a₁ a₂ b₁ b₂ : Velocity} {𝒜 𝒝 : Bilinear} {𝒢 ℋ : Covector}
variable {ζ ι D₀ D₁ D₂ G₀ G₁ G₂ A₀ A₁ A₂ : ℝ}
variable {Φ Ψ Φ₁ Φ₂ : RayField} {y y₁ y₂ : RayPoint}

theorem translate_norm (ξ : Velocity) : ‖translate ξ‖ = ‖ξ‖ := by
  simp [translate,Prod.norm_def]

theorem steerVector_norm (v ξ : Velocity) (hx : 0 < z₀.1) :
    ‖steerVector ξ (node v z₀)‖ = ‖ξ‖ := by
  simp only [steerVector,steer_node v ξ hx,Prod.norm_def,max_eq_left (twist_le _ _),max_self]

theorem ray_eval (A : RayPoint →L[ℝ] ℝ) (h : ‖y‖ = 1) : |A y| ≤ ‖A‖ := by
  simpa only [h,mul_one,Real.norm_eq_abs] using A.le_opNorm y

theorem RayDecay.fixed_bound (h : RayDecay Φ M) (v : Velocity) (x : Spin) (hξ : ‖ξ‖ = 1) :
    |fixed Φ ξ (node v x)| ≤ M * reserve v x :=
  (ray_eval _ ((translate_norm ξ).trans hξ)).trans (h.reserve_first v x)

theorem RayDecay.steered_bound (h : RayDecay Φ M) (v : Velocity) (hx : 0 < z₀.1)
    (hξ : ‖ξ‖ = 1) : |steered Φ ξ (node v z₀)| ≤ M * reserve v z₀ :=
  (ray_eval _ ((steerVector_norm v ξ hx).trans hξ)).trans (h.reserve_first v z₀)

theorem RayDecay.moving_bound (h : RayDecay Φ M) (hz : Vanishes Φ) (hγ : VerySoft γ)
    (v : Velocity) (hx : 0 < z₀.1) (hξ : ‖ξ‖ = 1) :
    |moving Φ γ ξ (node v z₀)| ≤ 4*M*reserve v z₀ := by
  rw [moving_node _ _ _ _ hx,mul_comm (radialOne _ _ _)]
  have he := cancel_speed hx (h.linear hz v hx) (radialOne_le hγ hx hξ)
  exact (abs_add_le _ _).trans ((add_le_add (h.steered_bound v hx hξ) he).trans_eq (by ring))

theorem RayDecay.damped_fixed (h : RayDecay Φ M) (hf : Flat Φ) (v : Velocity)
    (hξ : ‖ξ‖ = 1) : Damped (fixed Φ ξ) v :=
  damped_of_reserve h.nonneg (fun x _ => h.fixed_bound v x hξ) (fun _ hx =>
    (ray_eval _ ((translate_norm ξ).trans hξ)).trans (h.vanishing_derivative hf v hx))

theorem RayDecay.damped_moving (h : RayDecay Φ M) (hz : Vanishes Φ) (hf : Flat Φ)
    (hγ : VerySoft γ) (v : Velocity) (hξ : ‖ξ‖ = 1) :
    Damped (moving Φ γ ξ) v := by
  refine damped_of_reserve (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) h.nonneg)
    (fun x hx => h.moving_bound hz hγ _ hx hξ) ?_
  intro x hx
  have hh := h.quadratic hz hf v hx
  rw [sq,← mul_assoc] at hh
  have he := cancel_speed hx hh (radialOne_le hγ hx hξ)
  have hi := (ray_eval _ ((steerVector_norm v ξ hx).trans hξ)).trans
    (h.vanishing_derivative hf v hx)
  rw [moving_node _ _ _ _ hx,mul_comm (radialOne _ _ _)]
  exact (abs_add_le _ _).trans ((add_le_add hi he).trans_eq (by ring))

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
