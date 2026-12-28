import FengWangKac.BoltzmannAppendixScatteringFamily

/-! # Exact first and second contact tests for every folded angular cutoff -/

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

theorem angle_aggregate {P Q H : ℝ → ℝ} (hP : Integrable P ρ) (hQ : Integrable Q ρ)
    (he : ∀ᵐ θ ∂ρ, H θ = a * P θ + B * Q θ) :
    Integrable H ρ ∧ (∫ θ, H θ ∂ρ) = a * (∫ θ, P θ ∂ρ) + B * ∫ θ, Q θ ∂ρ := by
  refine ⟨((hP.const_mul a).add (hQ.const_mul B)).congr (EventuallyEq.symm he),?_⟩
  rw [integral_congr_ae (show H =ᵐ[ρ] fun θ => a * P θ + B * Q θ from he),
    integral_add (hP.const_mul _) (hQ.const_mul _),integral_const_mul,integral_const_mul]

theorem slope_integral (hf : Datum f C s L) (hb : b.Folded) (hc : b.Cutoff)
    (hγ : VerySoft γ) (K : ℝ) (v : Velocity) (hξ : ‖ξ‖ = 1) :
    Integrable (firstAverage f γ K v ξ) (angleMeasure b) ∧
    slopeTest f (Q (full b γ) f f) v ξ K =
      ∫ θ, firstAverage f γ K v ξ θ ∂angleMeasure b := by
  letI := hc.angleFinite
  obtain ⟨M,h,_⟩ := scattering_families hf hb
  obtain ⟨hi,hd⟩ := h.direction hγ v ξ
  obtain ⟨hj,he⟩ := angle_aggregate (H := firstAverage f γ K v ξ)
    (h.angle_int hγ v) hi ((angleMeasure_range hb).mono fun _ hθ =>
      (first_average hf hγ K v hξ hθ).2)
  refine ⟨hj,?_⟩
  rw [he,operator_mean hf hb hc hγ,slopeTest,slopeSpeed,hd]
  unfold testWeight angleMean
  ring

theorem bend_integral (hf : Datum f C s L) (hb : b.Folded) (hc : b.Cutoff)
    (hγ : VerySoft γ) (K : ℝ) (v : Velocity) (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) :
    Integrable (secondAverage f γ K v ξ η) (angleMeasure b) ∧
    bendTest f (Q (full b γ) f f) v ξ η K =
      ∫ θ, secondAverage f γ K v ξ η θ ∂angleMeasure b := by
  letI := hc.angleFinite
  obtain ⟨M,h,h'⟩ := scattering_families hf hb
  obtain ⟨hi,hd⟩ := h.second h' hγ v ξ hη
  obtain ⟨hj,he⟩ := angle_aggregate (H := secondAverage f γ K v ξ η)
    (h.angle_int hγ v) hi ((angleMeasure_range hb).mono fun _ hθ =>
      (second_average hf hγ K v hξ hη hθ).2)
  refine ⟨hj,?_⟩
  rw [he,operator_mean hf hb hc hγ,bendTest,bendSpeed,hd]
  unfold testWeight angleMean
  ring

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
