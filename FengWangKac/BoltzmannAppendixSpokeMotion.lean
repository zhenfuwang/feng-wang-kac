import FengWangKac.BoltzmannAppendixAlong

/-! # The two velocity derivatives in Cartesian spoke coordinates -/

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

def normalRatio (ξ : Velocity) (y : RayPoint) := ⟪ξ,y.2.1⟫_ℝ / ‖y.2.1‖^2
def sideRatio (ξ : Velocity) (y : RayPoint) := ⟪ξ,y.2.2⟫_ℝ / ‖y.2.1‖^2

def steer (ξ : Velocity) (y : RayPoint) :=
  normalRatio ξ y • y.2.2 - sideRatio ξ y • y.2.1

def translate (ξ : Velocity) : RayPoint := (ξ,0,0)
def steerVector (ξ : Velocity) (y : RayPoint) : RayPoint := (ξ,ξ,steer ξ y)

def fixed (Φ : RayField) (ξ : Velocity) (y : RayPoint) :=
  fderiv ℝ Φ y (translate ξ)

def moving (Φ : RayField) (γ : ℝ) (ξ : Velocity) (y : RayPoint) :=
  fderiv ℝ Φ y (steerVector ξ y) + γ * normalRatio ξ y * Φ y

theorem along_obs (y d : RayPoint) : Along y d Prod.fst d.1 :=
  ⟨differentiableAt_fst,(by rw [fderiv_fst]; rfl)⟩

theorem along_first (y d : RayPoint) : Along y d (fun w => w.2.1) d.2.1 := by
  have he := (hasFDerivAt_fst (𝕜 := ℝ) (p := y.2)).comp y
    (hasFDerivAt_snd (𝕜 := ℝ) (p := y))
  exact ⟨he.differentiableAt,congrArg (fun L : RayPoint →L[ℝ] Velocity => L d) he.fderiv⟩

theorem along_second (y d : RayPoint) : Along y d (fun w => w.2.2) d.2.2 := by
  have he := (hasFDerivAt_snd (𝕜 := ℝ) (p := y.2)).comp y
    (hasFDerivAt_snd (𝕜 := ℝ) (p := y))
  exact ⟨he.differentiableAt,congrArg (fun L : RayPoint →L[ℝ] Velocity => L d) he.fderiv⟩

theorem normalRatio_node (v ξ : Velocity) (hx : 0 < z₀.1) :
    normalRatio ξ (node v z₀) = ⟪ξ,ray z₀.2⟫_ℝ / z₀.1 := by
  rw [normalRatio,node_norm,abs_of_pos hx,node]
  simp only [real_inner_smul_right]
  field_simp

theorem sideRatio_node (v ξ : Velocity) (hx : 0 < z₀.1) :
    sideRatio ξ (node v z₀) = ⟪ξ,side z₀.2⟫_ℝ / z₀.1 := by
  rw [sideRatio,node_norm,abs_of_pos hx,node]
  simp only [real_inner_smul_right]
  field_simp

theorem steer_node (v ξ : Velocity) (hx : 0 < z₀.1) :
    steer ξ (node v z₀) = twist z₀.2 ξ := by
  rw [steer,normalRatio_node v ξ hx,sideRatio_node v ξ hx,node,twist]
  simp only [smul_smul,div_mul_cancel₀ _ hx.ne']

theorem steerVector_node (v ξ : Velocity) (hx : 0 < z₀.1) :
    steerVector ξ (node v z₀) = translate ξ + horizontal z₀.2 ξ := by
  simp [steerVector,steer_node v ξ hx,translate,horizontal,Prod.mk_add_mk]

theorem moving_sub (Φ : RayField) (γ : ℝ) (v ξ : Velocity) (hx : 0 < z₀.1) :
    moving Φ γ ξ (node v z₀) - fixed Φ ξ (node v z₀) = divergence Φ γ v ξ z₀ := by
  rw [moving,fixed,divergence,steerVector_node v ξ hx,map_add,normalRatio_node v ξ hx,radialOne]
  ring

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
