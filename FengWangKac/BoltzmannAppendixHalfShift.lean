import FengWangKac.BoltzmannAppendixIntegratedFar

/-! # Half-angle change of variables before transferring the gradient -/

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

theorem subtract_baseline (hΦ : RayDecay Φ M) (hΨ : RayDecay Ψ L)
    (hγ : VerySoft γ) (v : Velocity) :
    rayAverage γ (Φ-Ψ) v = rayAverage γ Φ v - rayAverage γ Ψ v := by
  rw [rayAverage,rayAverage,rayAverage,← integral_sub (hΦ.integrable hγ v) (hΨ.integrable hγ v)]
  rfl

theorem change_gain (hc : Continuous f) (γ : ℝ) (hθ : FoldAngle θ) (v : Velocity) :
    rayAverage γ (rayProduct f (fired θ) (returned θ)) v =
      gainFactor γ θ * rayAverage γ (rayProduct f (shifted θ) incoming) v := by
  have hh := gain_formula hθ.half_pos γ v (F := fun z => f (v+z.2)*f z.1)
    (show Continuous (fun z : Pair => f (v+z.2)*f z.1) by fun_prop).measurable
  simp only [rayAverage,sample,rayProduct,fired_at,returned_at,shifted_at,incoming_at]
  exact hh

theorem shift_average (hf : Datum f C s L) (hγ : VerySoft γ) (hθ : FoldAngle θ) :
    rayAverage γ (scattering f θ) = fun v =>
      gainFactor γ θ * rayAverage γ (displaced f θ) v +
      (gainFactor γ θ - 1) * rayAverage γ (baseline f) v := by
  obtain ⟨M,hj⟩ := datum_jet hf
  have h : RayDecay (baseline f) (64*M^2) := initial_projection.bound hf.smooth hj
  funext v
  rw [scattering,displaced,subtract_baseline ((impact_projection hθ).bound hf.smooth hj) h hγ,
    subtract_baseline ((shifted_projection hθ).bound hf.smooth hj) h hγ,
    change_gain hf.smooth.continuous γ hθ]
  ring

theorem shift_direction (hf : Datum f C s L) (hγ : VerySoft γ)
    (hθ : FoldAngle θ) (v : Velocity) (hξ : ‖ξ‖ = 1) :
    rayAverage γ (fixed (scattering f θ) ξ) v =
      gainFactor γ θ * rayAverage γ (moving (displaced f θ) γ ξ) v +
      (gainFactor γ θ - 1) * rayAverage γ (fixed (baseline f) ξ) v := by
  obtain ⟨M,hj⟩ := datum_jet hf
  have h : RayDecay (baseline f) (64*M^2) := initial_projection.bound hf.smooth hj
  have hd := displaced_decay hf.smooth hj hθ
  have hs := scattering_decay hf.smooth hj hθ
  have h₁ := ((hd.differentiable hγ v).hasFDerivAt.const_smul (gainFactor γ θ))
  have h₂ := ((h.differentiable hγ v).hasFDerivAt.const_smul (gainFactor γ θ - 1))
  rw [← hs.direction hγ,shift_average hf hγ hθ]
  change fderiv ℝ (gainFactor γ θ • rayAverage γ (displaced f θ) +
    (gainFactor γ θ - 1) • rayAverage γ (baseline f)) v ξ = _
  rw [(h₁.add h₂).fderiv,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,smul_eq_mul,h.direction hγ,hd.direction hγ,hd.first_transfer (displaced_zero f θ) hγ v hξ]

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
