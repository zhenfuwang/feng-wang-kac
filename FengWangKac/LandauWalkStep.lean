import FengWangKac.LandauWalkSweep

/-! # Positive explicit approximation to the regularized nonlinear Landau flow -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Walk

variable {W : Field} {F G : Params → ℝ} {θ : Params}
variable {μ : Measure Velocity} {g₀ g₁ : Velocity → Velocity → ℝ}
variable {𝓜 : Model R}

def step (𝓜 : Model R) (δ : ℝ) (f : Velocity → ℝ) (x : Velocity) :=
  sweep 𝓜 δ f x + δ * reaction 𝓜.source f x

def growth (B : ℝ) := 8*π*B^2

theorem growth_pos (hB : 0 < B) : 0 < growth B := by unfold growth; positivity

theorem step_smooth (𝓜 : Model R) (δ : ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (step 𝓜 δ f) :=
  (sweep_smooth 𝓜 δ hf).add (contDiff_const.mul (reaction_smooth 𝓜.smooth hf))

theorem step_data (𝓜 : Model R) (hd : 0 ≤ δ) (hf : Data R B f) :
    Data R (B + δ*growth B) (step 𝓜 δ f) where
  smooth := step_smooth 𝓜 δ hf.smooth
  support := by
    intro x hx
    rw [step,(sweep_data 𝓜 δ hf).support x hx,hf.support.react _ x hx,mul_zero,add_zero]
  range x := by
    have hs := (sweep_data 𝓜 δ hf).range x
    have hm := 𝓜.range x
    have hh : 0 ≤ reaction 𝓜.source f x :=
      mul_nonneg hm.1 (mul_self_nonneg _)
    have hu : reaction 𝓜.source f x ≤ growth B :=
      mul_le_mul hm.2 (by rw [sq];exact mul_self_le_mul_self (hf.nonneg x) (hf.range x).2)
        (mul_self_nonneg _) (by positivity)
    exact ⟨add_nonneg hs.1 (mul_nonneg hd hh),add_le_add hs.2 (mul_le_mul_of_nonneg_left hu hd)⟩

theorem step_bundle (𝓜 : Model R) (hf : ContDiff ℝ ∞ f) (δ : ℝ) (n : ℕ) (x : Velocity) :
    bundle n (step 𝓜 δ f) x = bundle n (sweep 𝓜 δ f) x +
      δ • bundle n (reaction 𝓜.source f) x := by
  have he := reaction_smooth 𝓜.smooth hf
  exact (add_bundle (sweep_smooth 𝓜 δ hf) (contDiff_const.mul he) n x).trans
    (congrArg (_ + ·) (scale_bundle he δ n x))

end Walk

end Landau

end FengWangKac
