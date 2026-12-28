import FengWangKac.BoltzmannAppendixAngleAverage

/-! # Uniform differentiation on translated ray nodes -/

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

def insertion : Velocity →L[ℝ] RayPoint := ContinuousLinearMap.inl ℝ Velocity Pair

def atVelocity (Φ : RayField) (x : Spin) (v : Velocity) := Φ (node v x)

theorem node_translation (x : Spin) (v : Velocity) :
    HasFDerivAt (fun w => node w x) insertion v := by
  have he : (fun w => node w x) = fun w => insertion w + node 0 x := by
    funext w
    change (w,_) = (w+0,(0:Pair) + _)
    rw [zero_add,add_zero]
    rfl
  rw [he]
  exact (insertion.hasFDerivAt).add_const _

theorem field_translation (hΦ : Differentiable ℝ Φ) (x : Spin) (v : Velocity) :
    HasFDerivAt (atVelocity Φ x) ((fderiv ℝ Φ (node v x)).comp insertion) v :=
  (hΦ _).hasFDerivAt.comp _ (node_translation x v)

theorem translation_eval (hΦ : Differentiable ℝ Φ) (x : Spin) (v ξ : Velocity) :
    fderiv ℝ (atVelocity Φ x) v ξ = fixed Φ ξ (node v x) := by
  rw [(field_translation hΦ x v).fderiv]
  rfl

theorem translation_bound (hΦ : Differentiable ℝ Φ) (x : Spin) (v : Velocity) :
    ‖fderiv ℝ (atVelocity Φ x) v‖ ≤ ‖fderiv ℝ Φ (node v x)‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro ξ
  rw [translation_eval hΦ,fixed,← translate_norm ξ]
  exact ContinuousLinearMap.le_opNorm _ _

theorem fixed_diff (hΦ : ContDiff ℝ 2 Φ) (ξ : Velocity) :
    Differentiable ℝ (fixed Φ ξ) :=
  ((hΦ.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl).clm_apply
    (differentiable_const _)

theorem fixed_first_bound (hΦ : ContDiff ℝ 2 Φ) (hξ : ‖ξ‖ = 1) (y : RayPoint) :
    ‖fderiv ℝ (fixed Φ ξ) y‖ ≤ ‖fderiv ℝ (fderiv ℝ Φ) y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (fderiv ℝ (fderiv ℝ Φ) y)) ?_
  intro d
  rw [fixed_derivative hΦ]
  exact ((fderiv ℝ (fderiv ℝ Φ) y d).le_opNorm _).trans (by
    rw [translate_norm,hξ,mul_one];exact ContinuousLinearMap.le_opNorm _ _)

theorem local_tail (x : Spin) (hw : ‖w-v‖ ≤ 1) :
    tail 4 (partner w x) ≤ 16 * reserve v x := by
  have he : partner w x = partner v x + (w-v) := by unfold partner;abel
  rw [he]
  exact (tail_local 4 hw _).trans (by
    rw [show (2:ℝ)^4 = 16 by norm_num]
    exact mul_le_mul_of_nonneg_left (tail_reserve v x) (by norm_num : (0:ℝ) ≤ 16))

def inFrame (P : ℝ → RayField) (z : ℝ × Spin) := atVelocity (P z.1) z.2

structure FieldFamily (ρ : Measure ℝ) (P : ℝ → RayField) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  joint : Continuous (Function.uncurry (inFrame P))
  regular : ∀ θ, Differentiable ℝ (P θ)
  bounds : ∀ᵐ θ ∂ρ, ∀ v x, |P θ (node v x)| ≤ M * tail 4 (partner v x) ∧
    ‖fderiv ℝ (P θ) (node v x)‖ ≤ M * tail 4 (partner v x)

theorem family_of_decay {P : ℝ → RayField} (hm : 0 ≤ M)
    (hj : Continuous (Function.uncurry (inFrame P))) (hd : ∀ θ, ContDiff ℝ 2 (P θ))
    (hh : ∀ᵐ θ ∂ρ, RayDecay (P θ) M) :
    FieldFamily ρ P M :=
  ⟨hm,hj,fun θ => (hd θ).differentiable (by norm_num),
    hh.mono fun _ h v x => ⟨h.value v x,h.first v x⟩⟩

theorem family_of_fixed {P : ℝ → RayField} (hm : 0 ≤ M) (hξ : ‖ξ‖ = 1)
    (hj : Continuous (Function.uncurry (inFrame fun θ => fixed (P θ) ξ)))
    (hd : ∀ θ, ContDiff ℝ 2 (P θ)) (hh : ∀ᵐ θ ∂ρ, RayDecay (P θ) M) :
    FieldFamily ρ (fun θ => fixed (P θ) ξ) M := by
  refine ⟨hm,hj,fun θ => fixed_diff (hd θ) ξ,hh.mono fun θ h v x => ⟨?_,?_⟩⟩
  · rw [fixed,← Real.norm_eq_abs]
    exact ((fderiv ℝ (P θ) _).le_opNorm _).trans (by rw [translate_norm,hξ,mul_one];exact h.first v x)
  exact (fixed_first_bound (hd θ) hξ _).trans (h.second v x)

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
