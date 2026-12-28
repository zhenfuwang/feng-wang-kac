import FengWangKac.BoltzmannAppendixHalfShift

/-! # Separating the radial derivative of a displacement from the regular loss correction -/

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

def raised (v : Velocity) (x : Spin) (θ : ℝ) := v + recoil θ x

def shiftRatio (f : Velocity → ℝ) (v : Velocity) (x : Spin) (θ : ℝ) :=
  f (raised v x θ) / f v

def shiftTurn (f : Velocity → ℝ) (v ξ : Velocity) (x : Spin) (θ : ℝ) :=
  slope f (raised v x θ) (tan (θ/2) • twist x.2 ξ)

def shiftForm (f : Velocity → ℝ) (γ K : ℝ) (v ξ : Velocity) (θ : ℝ) (x : Spin) :=
  f (partner v x) * ((shiftRatio f v x θ - 1) + 2*slope f v ξ / K *
    (shiftRatio f v x θ * (slope f (raised v x θ) ξ - slope f v ξ + shiftTurn f v ξ x θ) +
      radialOne γ x ξ * (shiftRatio f v x θ - 1)))

def baseForm (f : Velocity → ℝ) (K : ℝ) (v ξ : Velocity) (x : Spin) :=
  f (partner v x) * (1 + 2*slope f v ξ / K * slope f (partner v x) ξ)

def shiftedTest (f : Velocity → ℝ) (γ K : ℝ) (v ξ : Velocity) (θ : ℝ) (x : Spin) :=
  gainFactor γ θ * shiftForm f γ K v ξ θ x + (gainFactor γ θ - 1) * baseForm f K v ξ x

theorem shifted_product (hp : ∀ v, 0 < f v) (v : Velocity) (x : Spin) (θ : ℝ) :
    rayProduct f (shifted θ) incoming (node v x) =
      f v * shiftRatio f v x θ * f (partner v x) := by
  rw [rayProduct,shifted_at,incoming_at,shiftRatio,raised]
  field_simp [(hp v).ne']

theorem displaced_at (hp : ∀ v, 0 < f v) (v : Velocity) (x : Spin) (θ : ℝ) :
    displaced f θ (node v x) = f v * f (partner v x) * (shiftRatio f v x θ - 1) := by
  rw [displaced,Pi.sub_apply,shifted_product hp,baseline,rayProduct,observation_at,incoming_at]
  ring

theorem displaced_first (hf : ContDiff ℝ 2 f) (hp : ∀ v, 0 < f v)
    (v ξ : Velocity) (θ : ℝ) (hx : 0 < z₀.1) :
    steered (displaced f θ) ξ (node v z₀) = f v * f (partner v z₀) *
      (shiftRatio f v z₀ θ * (slope f (raised v z₀ θ) ξ + shiftTurn f v ξ z₀ θ) - slope f v ξ) := by
  have hd := hf.differentiable (by norm_num)
  have hb : ContDiff ℝ 2 (baseline f) := rayProduct_smooth hf _ _
  rw [displaced,steered_sub (rayProduct_smooth hf _ _) hb,baseline_first hd hp,
    steered,relative_first hd hp,shifted_product hp,shifted_at,incoming_at,
    shifted_motion _ _ _ hx,incoming_motion,pairSlope,map_zero,add_zero,map_add,shiftTurn,raised]
  ring

theorem shift_at_node (hf : ContDiff ℝ 2 f) (hp : ∀ v, 0 < f v)
    (γ K : ℝ) (v ξ : Velocity) (θ : ℝ) (hx : 0 < z₀.1) :
    shiftForm f γ K v ξ θ z₀ =
      testWeight (2*slope f v ξ / K) (slope f v ξ) f v * displaced f θ (node v z₀) +
      (2*slope f v ξ / K / f v) * moving (displaced f θ) γ ξ (node v z₀) := by
  rw [moving_node _ _ _ _ hx,displaced_first hf hp _ _ _ hx,displaced_at hp,testWeight,shiftForm]
  field_simp [(hp v).ne']
  ring

theorem base_at_node (hf : ContDiff ℝ 2 f) (hp : ∀ v, 0 < f v)
    (K : ℝ) (v ξ : Velocity) (x : Spin) :
    baseForm f K v ξ x =
      testWeight (2*slope f v ξ / K) (slope f v ξ) f v * baseline f (node v x) +
      (2*slope f v ξ / K / f v) * fixed (baseline f) ξ (node v x) := by
  have ho : observation (translate ξ) = ξ := rfl
  have hi : incoming (translate ξ) = ξ := sub_zero _
  rw [baseForm,baseline,fixed,relative_first (hf.differentiable (by norm_num)) hp,
    rayProduct,observation_at,incoming_at,ho,hi,pairSlope,testWeight]
  field_simp [(hp v).ne']
  ring

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
