import FengWangKac.BoltzmannAppendixCompactDerivative

/-! # Differentiable functions of the observation velocity and two spokes -/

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

abbrev RayPoint := Velocity × Pair
abbrev RayField := RayPoint → ℝ

def node (v : Velocity) (x : Spin) : RayPoint :=
  (v,x.1 • ray x.2,x.1 • side x.2)

def RegularField (P : RayField) : Prop := ∀ y : RayPoint, y.2.1 ≠ 0 → ContDiffAt ℝ 1 P y

theorem node_eq (v : Velocity) (x : Spin) : node v x = (v,spoke x 0,spinTangent x) := by
  rw [spoke_ray,tangent_side]
  rfl

@[fun_prop] theorem node_continuous (v : Velocity) : Continuous (node v) := by
  unfold node
  fun_prop

theorem node_norm (v : Velocity) (x : Spin) : ‖(node v x).2.1‖ = |x.1| := by
  simp [node,norm_smul]

theorem node_ne (v : Velocity) (hx : 0 < z₀.1) : (node v z₀).2.1 ≠ 0 := by
  rw [← norm_ne_zero_iff,node_norm]
  exact (abs_pos.mpr hx.ne').ne'

theorem field_average {P : RayField} (hP : RegularField P)
    {X X' : ℝ → Frame → RayPoint} {W W' : ℝ → Frame → Velocity}
    {S : Set ℝ} (ht : S ∈ 𝓝 t)
    (hn : ∀ s ∈ S, ∀ F, (X s F).2.1 ≠ 0)
    (hx : Continuous (Function.uncurry X)) (hx' : Continuous (Function.uncurry X'))
    (hw : Continuous (Function.uncurry W)) (hw' : Continuous (Function.uncurry W'))
    (hd : ∀ s ∈ S, ∀ F, HasDerivAt (fun a => X a F) (X' s F) s)
    (he : ∀ s ∈ S, ∀ F, HasDerivAt (fun a => W a F) (W' s F) s) (ξ : Velocity) :
    HasDerivAt (fun r => ∫ F, ⟪ξ,W r F⟫_ℝ * P (X r F) ∂uniformFrame)
      (∫ F, ⟪ξ,W' t F⟫_ℝ * P (X t F) +
        ⟪ξ,W t F⟫_ℝ * fderiv ℝ P (X t F) (X' t F) ∂uniformFrame) t := by
  have hc : ContinuousOn (P ∘ Function.uncurry X) (S ×ˢ (univ : Set Frame)) := by
    intro z hz
    exact ((hP _ (hn _ hz.1 z.2)).continuousAt.comp (f := Function.uncurry X) (hx.continuousAt (x := z))).continuousWithinAt
  have hf : ContinuousOn (fderiv ℝ P ∘ Function.uncurry X) (S ×ˢ (univ : Set Frame)) := by
    intro z hz
    have hi := (hP _ (hn _ hz.1 z.2)).fderiv_right (m := 0) (by norm_num)
    exact (hi.continuousAt.comp (f := Function.uncurry X) (hx.continuousAt (x := z))).continuousWithinAt
  have hi := (continuous_const (y := ξ)).inner (𝕜 := ℝ) hw
  have hj := (continuous_const (y := ξ)).inner (𝕜 := ℝ) hw'
  refine compact_derivative (P := fun r F => ⟪ξ,W r F⟫_ℝ * P (X r F))
    (Q := fun r F => ⟪ξ,W' r F⟫_ℝ * P (X r F) +
      ⟪ξ,W r F⟫_ℝ * fderiv ℝ P (X r F) (X' r F)) ht ?_ ?_ ?_
  · intro s hs
    exact (hi.continuousOn.mul hc).comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ => ⟨hs,mem_univ _⟩)
  · exact (hj.continuousOn.mul hc).add (hi.continuousOn.mul (hf.clm_apply hx'.continuousOn))
  intro s hs F
  have h₁ := (innerSL ℝ ξ).hasFDerivAt.comp_hasDerivAt s (he s hs F)
  have h₂ := ((hP _ (hn s hs F)).differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt s
    (hd s hs F)
  exact h₁.mul h₂

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
