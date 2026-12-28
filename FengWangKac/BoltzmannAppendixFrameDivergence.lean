import FengWangKac.BoltzmannAppendixFrameDerivative

/-! # Reassembling the spherical divergence from the two plane rotations -/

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

def radialVector (F : Frame) : RayPoint := (0,ray F,side F)

def horizontal (F : Frame) (ξ : Velocity) : RayPoint := (0,ξ,twist F ξ)

theorem resolve_horizontal (F : Frame) (r : ℝ) (ξ : Velocity) :
    ⟪ξ,ray F⟫_ℝ • (r • radialVector F) +
      ⟪ξ,side F⟫_ℝ • turnRate r true 0 F +
      ⟪ξ,normal F⟫_ℝ • turnRate r false 0 F = r • horizontal F ξ := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [turnRate,radialVector,horizontal]
  · simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      turnRate,radialVector,horizontal,tangentAt_zero,plane,↓reduceIte,Bool.false_eq_true]
    have he := congrArg (r • ·) (resolve F ξ)
    exact Eq.trans (by module) he
  simp only [Prod.snd_add,Prod.smul_snd,turnRate,radialVector,horizontal,
    sideRate,axisAt_zero,Bool.false_eq_true,↓reduceIte,twist]
  module

def fluxDerivative (Φ : RayField) (v ξ : Velocity) (x : Spin) :=
  ⟪ξ,ray x.2⟫_ℝ * fderiv ℝ Φ (node v x) (radialVector x.2)

def flux (Φ : RayField) (v ξ : Velocity) (x : Spin) :=
  ⟪ξ,ray x.2⟫_ℝ * Φ (node v x)

def divergence (Φ : RayField) (γ : ℝ) (v ξ : Velocity) (x : Spin) :=
  fderiv ℝ Φ (node v x) (horizontal x.2 ξ) + radialOne γ x ξ * Φ (node v x)

theorem divergence_eq (Φ : RayField) (γ : ℝ) (v ξ : Velocity) (hr : 0 < r) (F : Frame) :
    r * divergence Φ γ v ξ (r,F) =
      (γ+2) * flux Φ v ξ (r,F) + r * fluxDerivative Φ v ξ (r,F) +
        angularCorrection Φ v ξ r true F + angularCorrection Φ v ξ r false F := by
  have he := congrArg (fderiv ℝ Φ (node v (r,F))) (resolve_horizontal F r ξ)
  simp only [map_add,map_smul,smul_eq_mul] at he
  simp only [divergence,flux,fluxDerivative,angularCorrection,radialOne,plane,
    Bool.false_eq_true,↓reduceIte]
  rw [mul_add,← he]
  field_simp
  ring

theorem flux_int (hΦ : RegularField Φ) (v ξ : Velocity) (hr : 0 < r) :
    Integrable (fun F => flux Φ v ξ (r,F)) uniformFrame ∧
      Integrable (fun F => fluxDerivative Φ v ξ (r,F)) uniformFrame := by
  obtain ⟨ha,hb⟩ := field_continuous hΦ v hr
  have hc := (continuous_const (y := ξ)).inner (𝕜 := ℝ) ray_continuous
  exact ⟨frame_integrable (hc.mul ha),frame_integrable (hc.mul
    (hb.clm_apply (show Continuous radialVector from
      continuous_const.prodMk (ray_continuous.prodMk side_continuous))))⟩

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
