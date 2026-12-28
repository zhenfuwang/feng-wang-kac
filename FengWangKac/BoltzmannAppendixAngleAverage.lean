import FengWangKac.BoltzmannAppendixSpinForms

/-! # Recovering the cutoff operator by averaging the unsymmetrized field -/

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

structure Reflection (γ : ℝ) (τ : Spin → Spin) : Prop where
  preserving : MeasurePreserving τ (spinLaw γ) (spinLaw γ)
  radius : ∀ x, (τ x).1 = x.1
  first : ∀ x, ray (τ x).2 = ray x.2
  second : ∀ x, side (τ x).2 = -side x.2

theorem reflection (γ : ℝ) : ∃ τ, Reflection γ τ := by
  have h : ⟪circle 0,circle (π/2)⟫_ℝ = 0 := by simpa using circle_orthogonal 0
  obtain ⟨V,hV,hW⟩ := pair_frame (x := circle 0) (u := circle 0)
    (y := circle (π/2)) (v := -circle (π/2)) rfl (by simp) (by rw [inner_neg_right,h,neg_zero])
  have hm := (MeasurePreserving.id (radialLaw γ)).prod
    (measurePreserving_mul_right uniformFrame V)
  refine ⟨fun x => (x.1,x.2*V),hm,fun _ => rfl,fun x => ?_,fun x => ?_⟩
  · rw [circle_zero] at hV
    change frameMap V (basis 0) = basis 0 at hV
    simp only [ray,frame_mul,hV]
  have he : circle (π/2) = (equator : Velocity) := by simp [circle]
  rw [he] at hW
  change frameMap V (basis 1) = -basis 1 at hW
  simp only [side,frame_mul,hW,map_neg]

variable {σ' : Spin → Spin}

theorem Reflection.partner_eq (h : Reflection γ σ') (v : Velocity) (x : Spin) :
    partner v (σ' x) = partner v x := by
  rw [partner,partner,spoke_ray,spoke_ray,h.radius,h.first]

theorem Reflection.tangent (h : Reflection γ σ') (x : Spin) :
    spinTangent (σ' x) = -spinTangent x := by
  rw [tangent_side,tangent_side,h.radius,h.second,smul_neg]

theorem Reflection.kick_eq (h : Reflection γ σ') (θ : ℝ) (x : Spin) :
    kick θ (σ' x) = kick (-θ) x := by
  rw [kick_columns,kick_columns,h.tangent,spoke_ray,spoke_ray,h.radius,h.first,
    cos_neg,sin_neg,neg_div,neg_smul,smul_neg]

theorem scattering_sample (f : Velocity → ℝ) (v : Velocity) (θ : ℝ) :
    sample (scattering f θ) v = spinChange f v θ := by
  funext x
  rw [sample,scattering,Pi.sub_apply,baseline,rayProduct,rayProduct,fired_at,returned_at,
    observation_at,incoming_at]
  rfl

theorem half_drift (hf : Datum f C s L) (hγ : VerySoft γ) (v : Velocity) (hθ : FoldAngle θ) :
    (1/2:ℝ) * Decay.angularDrift γ f v θ = rayAverage γ (scattering f θ) v := by
  obtain ⟨σ',h⟩ := reflection γ
  obtain ⟨M,hj⟩ := datum_jet hf
  have hi := (scattering_decay hf.smooth hj hθ).integrable hγ v
  rw [scattering_sample] at hi
  have he : spinChange f v (-θ) = spinChange f v θ ∘ σ' := by
    funext x
    simp only [Function.comp_apply,spinChange,h.kick_eq,h.partner_eq]
  rw [Decay.angularDrift,he,integral_add hi (h.preserving.integrable_comp_of_integrable hi),
    rayAverage,scattering_sample]
  have hz := integral_preserving h.preserving hi.aestronglyMeasurable
  simp only [Function.comp_apply] at *
  rw [hz]
  ring

theorem operator_average (hf : Datum f C s L) (hb : b.Folded) (hc : b.Cutoff)
    (hγ : VerySoft γ) (v : Velocity) :
    Integrable (fun θ => rayAverage γ (scattering f θ) v) (angleMeasure b) ∧
    Q (full b γ) f f v = ∫ θ, rayAverage γ (scattering f θ) v ∂angleMeasure b := by
  obtain ⟨hi,he⟩ := Spread.log_frame hf.slice hb hγ v
  have hh : (fun θ => (1/2:ℝ) * Decay.angularDrift γ f v θ) =ᵐ[angleMeasure b]
      fun θ => rayAverage γ (scattering f θ) v :=
    (angular_range hb le_rfl).mono fun _ ht => half_drift hf hγ v ht
  refine ⟨(hi.const_mul _).congr hh,?_⟩
  rw [← softQ_cutoff hc hf.density hf.smooth.continuous,he,← integral_const_mul]
  exact integral_congr_ae hh

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
