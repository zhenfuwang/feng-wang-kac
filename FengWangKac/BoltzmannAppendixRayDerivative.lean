import FengWangKac.BoltzmannAppendixAngleDerivative

/-! # Differentiating a single ray average and assembling the full Hessian -/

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

theorem inFrame_constant (hΦ : Continuous Φ) :
    Continuous (Function.uncurry (inFrame fun _ => Φ)) := by
  change Continuous (fun z : (ℝ × Spin) × Velocity => Φ (node z.2 z.1.2))
  exact hΦ.comp (show Continuous (fun z : (ℝ × Spin) × Velocity => node z.2 z.1.2) by
    unfold node
    fun_prop)

theorem angle_constant (Φ : RayField) (γ : ℝ) :
    angleMean (Measure.dirac (0:ℝ)) γ (fun _ => Φ) = rayAverage γ Φ := by
  funext v
  simp [angleMean]

theorem RayDecay.family (h : RayDecay Φ M) (ρ : Measure ℝ) :
    FieldFamily ρ (fun _ => Φ) M :=
  family_of_decay h.nonneg (inFrame_constant h.smooth.continuous)
    (fun _ => h.smooth) (ae_of_all _ fun _ => h)

theorem RayDecay.direction (h : RayDecay Φ M) (hγ : VerySoft γ) (v ξ : Velocity) :
    fderiv ℝ (rayAverage γ Φ) v ξ = rayAverage γ (fixed Φ ξ) v := by
  have he := ((h.family (Measure.dirac 0)).direction hγ v ξ).2
  rwa [angle_constant,angle_constant] at he

theorem RayDecay.differentiable (h : RayDecay Φ M) (hγ : VerySoft γ) :
    Differentiable ℝ (rayAverage γ Φ) := by
  rw [← angle_constant]
  exact fun v => ((h.family _).derivative hγ v).2.differentiableAt

theorem diff_derivative (hd : ∀ i, Differentiable ℝ (D (basis i) f)) :
    Differentiable ℝ (fderiv ℝ f) := by
  have he : fderiv ℝ f = fun v => ∑ i, D (basis i) f v • EuclideanSpace.proj (𝕜 := ℝ) i := by
    funext v
    ext w
    rw [Sharp.Common.expansion,ContinuousLinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [he]
  exact Differentiable.fun_sum fun i _ => (hd i).smul (differentiable_const _)

theorem evaluate_second (hd : Differentiable ℝ (fderiv ℝ f)) (v ξ η : Velocity) :
    fderiv ℝ (fderiv ℝ f) v ξ η = fderiv ℝ (D η f) v ξ := by
  unfold D
  rw [((hd v).hasFDerivAt.clm_apply (hasFDerivAt_const η v)).fderiv]
  simp

variable [IsFiniteMeasure ρ] {Φ₀ : ℝ → RayField}

theorem FieldFamily.first_function (h : FieldFamily ρ Φ₀ M) (hγ : VerySoft γ)
    (η : Velocity) :
    D η (angleMean ρ γ Φ₀) = angleMean ρ γ (fun θ => fixed (Φ₀ θ) η) :=
  funext fun v => (h.direction hγ v η).2

theorem FieldFamily.second (h : FieldFamily ρ Φ₀ M)
    (h' : ∀ η, ‖η‖ = 1 → FieldFamily ρ (fun θ => fixed (Φ₀ θ) η) M)
    (hγ : VerySoft γ) (v ξ : Velocity) (hη : ‖η‖ = 1) :
    Integrable (fun θ => rayAverage γ (fixed (fixed (Φ₀ θ) η) ξ) v) ρ ∧
    fderiv ℝ (fderiv ℝ (angleMean ρ γ Φ₀)) v ξ η =
      angleMean ρ γ (fun θ => fixed (fixed (Φ₀ θ) η) ξ) v := by
  have hd : Differentiable ℝ (fderiv ℝ (angleMean ρ γ Φ₀)) := by
    refine diff_derivative fun i => ?_
    rw [h.first_function hγ]
    exact fun w => ((h' _ (norm_basis i)).derivative hγ w).2.differentiableAt
  rw [evaluate_second hd,h.first_function hγ]
  exact (h' η hη).direction hγ v ξ

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
