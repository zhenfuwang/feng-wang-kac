import FengWangKac.BoltzmannAppendixBalancedField

/-! # The balanced gain identity and its two fixed directional derivatives -/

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

theorem balanced_mean (hf : Datum f C s L) (hγ : VerySoft γ) (hθ : FoldAngle θ) (v : Velocity) :
    rayAverage γ (balanced f θ) v = 2 * rayAverage γ (displaced f θ) v := by
  obtain ⟨τ,h⟩ := reflection γ
  obtain ⟨M,hj⟩ := datum_jet hf
  have hi := (displaced_decay hf.smooth hj hθ).integrable hγ v
  have hj' := (opposite_decay hf.smooth hj hθ).integrable hγ v
  have he : sample (displaced f (-θ)) v = fun x => sample (displaced f θ) v (τ x) := by
    funext x
    simp only [sample,displaced,Pi.sub_apply,baseline,rayProduct,shifted_at,observation_at,incoming_at,
      h.partner_eq,recoil,h.tangent,neg_div,tan_neg,neg_smul,smul_neg]
  rw [rayAverage,rayAverage,balanced,two_mul]
  change (∫ x, sample (displaced f θ) v x + sample (displaced f (-θ)) v x ∂spinLaw γ) = _
  rw [integral_add hi hj',he,integral_preserving h.preserving hi.aestronglyMeasurable]

theorem balanced_gain (hf : Datum f C s L) (hγ : VerySoft γ) (hθ : FoldAngle θ) :
    rayAverage γ (scattering f θ) =
      (gainFactor γ θ / 2) • rayAverage γ (balanced f θ) +
      (gainFactor γ θ - 1) • rayAverage γ (baseline f) := by
  rw [shift_average hf hγ hθ]
  funext v
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,balanced_mean hf hγ hθ]
  ring

theorem RayDecay.fixed_mean (h : RayDecay Φ M) (hγ : VerySoft γ) (η : Velocity) :
    D η (rayAverage γ Φ) = rayAverage γ (fixed Φ η) :=
  funext fun v => h.direction hγ v η

theorem RayDecay.fixed_family (h : RayDecay Φ M) (hη : ‖η‖ = 1) (ρ : Measure ℝ) :
    FieldFamily ρ (fun _ => fixed Φ η) M :=
  family_of_fixed (P := fun _ => Φ) h.nonneg hη
    (inFrame_constant (fixed_diff h.smooth η).continuous) (fun _ => h.smooth) (ae_of_all _ fun _ => h)

theorem RayDecay.fixed_mean_diff (h : RayDecay Φ M) (hγ : VerySoft γ) (hη : ‖η‖ = 1) :
    Differentiable ℝ (rayAverage γ (fixed Φ η)) := by
  rw [← angle_constant]
  exact fun v => ((h.fixed_family hη _).derivative hγ v).2.differentiableAt

theorem RayDecay.double_mean (h : RayDecay Φ M) (hγ : VerySoft γ) (hη : ‖η‖ = 1)
    (ξ : Velocity) :
    D ξ (rayAverage γ (fixed Φ η)) = rayAverage γ (fixed (fixed Φ η) ξ) := by
  have he := (h.fixed_family hη (Measure.dirac 0)).first_function hγ ξ
  rwa [angle_constant,angle_constant] at he

theorem linear_direction (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (a b : ℝ) (ξ : Velocity) : D ξ (a • f + b • g) = a • D ξ f + b • D ξ g := by
  funext v
  unfold D
  rw [(((hf v).hasFDerivAt.const_smul a).add ((hg v).hasFDerivAt.const_smul b)).fderiv]
  rfl

theorem balanced_direction (hf : Datum f C s L) (hγ : VerySoft γ) (hθ : FoldAngle θ)
    (v ξ : Velocity) (hη : ‖η‖ = 1) :
    rayAverage γ (fixed (fixed (scattering f θ) η) ξ) v =
      gainFactor γ θ / 2 * rayAverage γ (fixed (fixed (balanced f θ) η) ξ) v +
      (gainFactor γ θ - 1) * rayAverage γ (fixed (fixed (baseline f) η) ξ) v := by
  obtain ⟨M,hj⟩ := datum_jet hf
  have h : RayDecay (baseline f) (64*M^2) := initial_projection.bound hf.smooth hj
  have hd := balanced_decay hf.smooth hj hθ
  have hs := scattering_decay hf.smooth hj hθ
  rw [← hs.double_mean hγ hη,← hs.fixed_mean hγ,balanced_gain hf hγ hθ,
    linear_direction (hd.differentiable hγ) (h.differentiable hγ),hd.fixed_mean hγ,h.fixed_mean hγ,
    linear_direction (hd.fixed_mean_diff hγ hη) (h.fixed_mean_diff hγ hη),
    hd.double_mean hγ hη,h.double_mean hγ hη]
  rfl

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
