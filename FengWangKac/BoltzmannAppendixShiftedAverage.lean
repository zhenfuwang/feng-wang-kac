import FengWangKac.BoltzmannAppendixShiftedTest

/-! # A regular baseline and one integrable displacement for the full first test -/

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

theorem shifted_average (hf : Datum f C s L) (hγ : VerySoft γ)
    (K : ℝ) (v : Velocity) (hξ : ‖ξ‖ = 1) (hθ : FoldAngle θ) :
    Integrable (shiftedTest f γ K v ξ θ) (spinLaw γ) ∧
      firstAverage f γ K v ξ θ = ∫ x, shiftedTest f γ K v ξ θ x ∂spinLaw γ := by
  obtain ⟨M,hj⟩ := datum_jet hf
  have h : RayDecay (baseline f) (64*M^2) := initial_projection.bound hf.smooth hj
  have hd := displaced_decay hf.smooth hj hθ
  obtain ⟨hi,hi'⟩ := rayAggregate γ v (g := shiftForm f γ K v ξ θ) (hd.integrable hγ v)
    (hd.moving_int (displaced_zero f θ) hγ v hξ)
    (fun _ hx => shift_at_node hf.smooth hf.density.pos γ K v ξ θ hx)
  obtain ⟨hb,hb'⟩ := rayAggregate γ v (g := baseForm f K v ξ) (h.integrable hγ v)
    (h.fixed_int hγ v hξ) (fun x _ => base_at_node hf.smooth hf.density.pos K v ξ x)
  refine ⟨(hi.const_mul _).add (hb.const_mul _),?_⟩
  rw [(first_average hf hγ K v hξ hθ).2,shift_average hf hγ hθ,
    shift_direction hf hγ hθ v hξ]
  unfold shiftedTest
  rw [integral_add (hi.const_mul _) (hb.const_mul _),integral_const_mul,integral_const_mul,hi',hb']
  ring

theorem shifted_grazing (hb : PowerAngles b β ν₀ (π/2) l D') (hγ : VerySoft γ)
    (he : 0 < ε) (hz : 0 < ζ) (hf : Datum f C' s L)
    (hw : Weight f c C s A) (ha : SlopeTouch f C s K v ξ) :
    slopeTest f (Q (full (tilted b (π/2) hb.exponent.1 he) γ) f f) v ξ K ≤
      (∫ θ in Iic (aperture ζ v), ∫ x, shiftedTest f γ K v ξ θ x ∂spinLaw γ
        ∂angleMeasure (tilted b (π/2) hb.exponent.1 he)) +
      farSlopeCost c C s A ζ * allowanceCost b γ * bracket v^2 := by
  refine (slope_grazing hb hγ he hz hf hw ha).trans_eq ?_
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (angleMeasure_range (tilt_folded hb.folded _ he _))] with θ ht
  exact (shifted_average hf hγ K v ha.unit ht).2

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
