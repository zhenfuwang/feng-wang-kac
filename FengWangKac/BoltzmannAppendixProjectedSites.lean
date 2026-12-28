import FengWangKac.BoltzmannAppendixLinearSites

/-! # Uniform projection bounds and energy conservation for every signed radius -/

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
variable {P₁ P₂ P₃ P₄ : Projection} {d₁ d₂ : RayPoint}

theorem shifted_op (hθ : FoldAngle θ) : ‖shifted θ‖ ≤ 4 := by
  rw [shifted]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  linarith only [observation_op,(mul_le_of_le_one_right (abs_nonneg _) lateral_op).trans hθ.half_tan,
    sin_le_one θ]

theorem fired_op (hθ : FoldAngle θ) : ‖fired θ‖ ≤ 4 :=
  (norm_add_le observation (impulse θ)).trans
    ((add_le_add observation_op (impulse_op hθ)).trans (by norm_num))

theorem returned_op (hθ : FoldAngle θ) : ‖returned θ‖ ≤ 4 :=
  (norm_sub_le incoming (impulse θ)).trans
    ((add_le_add incoming_op (impulse_op hθ)).trans (by norm_num))

theorem post_energy (v : Velocity) (x : Spin) (θ : ℝ) :
    energy (post v x θ,other v x θ) = energy (v,partner v x) := by
  have hc : center (post v x θ,other v x θ) = center (v,partner v x) := by
    simp only [center,post,other]
    module
  have hh : relative (post v x θ,other v x θ) = spoke x θ := by
    simp only [relative,post,other,partner,kick]
    module
  have hi : relative (v,partner v x) = spoke x 0 := sub_sub_cancel _ _
  rw [energy_eq,energy_eq,hc,speed,speed,hh,hi,spoke_norm,spoke_norm]

theorem initial_projection : Projected observation incoming := by
  refine ⟨observation_op.trans (by norm_num),incoming_op.trans (by norm_num),fun v x => ?_⟩
  rw [incoming_at,observation_at]
  exact (mul_le_of_le_one_left (tail_pos _ _).le (tail_one _ _)).trans (tail_anti (by decide) _)

theorem impact_projection (hθ : FoldAngle θ) : Projected (fired θ) (returned θ) := by
  refine ⟨fired_op hθ,returned_op hθ,fun v x => ?_⟩
  rw [fired_at,returned_at]
  exact (tail_trade 4 (post_energy v x θ)).trans
    (mul_le_of_le_one_left (tail_pos _ _).le (tail_one _ _))

theorem shifted_projection (hθ : FoldAngle θ) : Projected (shifted θ) incoming := by
  refine ⟨shifted_op hθ,incoming_op.trans (by norm_num),fun v x => ?_⟩
  rw [incoming_at]
  exact (mul_le_of_le_one_left (tail_pos _ _).le (tail_one _ _)).trans (tail_anti (by decide) _)

@[fun_prop] theorem impulse_cont : Continuous impulse := by
  unfold impulse
  fun_prop

@[fun_prop] theorem fired_cont : Continuous fired := continuous_const.add impulse_cont
@[fun_prop] theorem returned_cont : Continuous returned := continuous_const.sub impulse_cont

theorem shifted_measurable : Measurable shifted := by
  unfold shifted
  simp_rw [Real.tan_eq_sin_div_cos]
  fun_prop

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
