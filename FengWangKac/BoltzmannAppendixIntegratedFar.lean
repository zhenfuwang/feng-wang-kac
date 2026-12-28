import FengWangKac.BoltzmannAppendixContactIntegral

/-! # Uniform control outside a velocity-dependent grazing interval -/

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

def aperture (ζ : ℝ) (v : Velocity) := ζ / bracket v^2

theorem aperture_pos (hz : 0 < ζ) (v : Velocity) : 0 < aperture ζ v :=
  div_pos hz (pow_pos (bracket_pos v) _)

theorem aperture_le (hz : 0 ≤ ζ) (v : Velocity) : aperture ζ v ≤ ζ :=
  div_le_self hz (one_le_pow₀ (bracket_ge_one v))

theorem aperture_iff (v : Velocity) (θ ζ : ℝ) :
    θ ≤ aperture ζ v ↔ θ * bracket v^2 ≤ ζ :=
  le_div_iff₀ (pow_pos (bracket_pos v) _)

theorem beyond_iff (v : Velocity) (θ ζ : ℝ) :
    aperture ζ v < θ ↔ Far ζ θ v := div_lt_iff₀ (pow_pos (bracket_pos v) _)

theorem split_budget {P : ℝ → ℝ} (hi : Integrable P ρ)
    (h : (∫ θ in Ioi r, P θ ∂ρ) ≤ M) :
    (∫ θ, P θ ∂ρ) ≤ (∫ θ in Iic r, P θ ∂ρ) + M := by
  rw [← integral_add_compl (measurableSet_Iic (a := r)) hi,compl_Iic]
  exact add_le_add le_rfl h

theorem slope_grazing (hb : PowerAngles b β ν₀ (π/2) l D') (hγ : VerySoft γ)
    (he : 0 < ε) (hz : 0 < ζ) (hf : Datum f C' s L)
    (hw : Weight f c C s A) (ha : SlopeTouch f C s K v ξ) :
    slopeTest f (Q (full (tilted b (π/2) hb.exponent.1 he) γ) f f) v ξ K ≤
      (∫ θ in Iic (aperture ζ v), firstAverage f γ K v ξ θ
        ∂angleMeasure (tilted b (π/2) hb.exponent.1 he)) +
      farSlopeCost c C s A ζ * allowanceCost b γ * bracket v^2 := by
  obtain ⟨hi,hh⟩ := slope_integral hf (tilt_folded hb.folded _ he _)
    (hb.tilted_cutoff he) hγ K v ha.unit
  rw [hh]
  refine split_budget hi (far_budget (P := firstForm f γ K v ξ) hb.folded hγ _ he
    (farSlopeCost_nonneg hw ζ) hi (fun _ ht => (first_average hf hγ K v ha.unit ht).1) ?_)
  intro θ ht hr x hx
  exact (show Site v x θ from ⟨hx,ht⟩).far_first hγ hw hz ((beyond_iff _ _ _).mp hr) ha

theorem bend_grazing (hb : PowerAngles b β ν₀ (π/2) l D') (hγ : VerySoft γ)
    (he : 0 < ε) (hz : 0 < ζ) (hf : Datum f C' s L)
    (hw : Weight f c C s A) (ha : BendTouch f C s K v ξ η) :
    bendTest f (Q (full (tilted b (π/2) hb.exponent.1 he) γ) f f) v ξ η K ≤
      (∫ θ in Iic (aperture ζ v), secondAverage f γ K v ξ η θ
        ∂angleMeasure (tilted b (π/2) hb.exponent.1 he)) +
      farBendCost c C s A ζ * allowanceCost b γ * bracket v^2 := by
  obtain ⟨hi,hh⟩ := bend_integral hf (tilt_folded hb.folded _ he _)
    (hb.tilted_cutoff he) hγ K v ha.left ha.right
  rw [hh]
  refine split_budget hi (far_budget (P := secondForm f γ K v ξ η) hb.folded hγ _ he
    (farBendCost_nonneg hw ζ) hi (fun _ ht => (second_average hf hγ K v ha.left ha.right ht).1) ?_)
  intro θ ht hr x hx
  exact (show Site v x θ from ⟨hx,ht⟩).far_second hγ hw hz ((beyond_iff _ _ _).mp hr) ha

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
