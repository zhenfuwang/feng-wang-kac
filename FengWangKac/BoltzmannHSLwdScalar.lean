import FengWangKac.BoltzmannHSLwdWork

/-! # Scalar Fisher comparison on a collision sphere -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

open MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ} {i j : Fin n} {V W : Configuration n} {p : Pair} {σ e d : Direction}
variable {F G H : Configuration n → ℝ} {x y z : State n} {C : Set (State n)}
variable {b : Angular} {γ ε δ Λ c h s t a r M K L : ℝ}

variable {τ u ν₀ l D : ℝ} {β : ℝ → ℝ}
variable {f g q : C(Direction, ℝ)} {R : Orthogonal}

variable {P : ℝ → SphereOperator} {ξ η v w u₀ : Velocity}
variable {A : Velocity →L[ℝ] Velocity} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

open Fisher
variable {x₀ y₀ u₁ u₂ : SphereFunction} {α : ℝ} {z₀ : Directions}

def Positive (g : SphereFunction) : Prop := ∀ e, 0 < g e

def slope (hg : Positive g) (x : SphereFunction) : SphereFunction :=
  ⟨fun e => x e / g e,x.continuous.div g.continuous (fun e => (hg e).ne')⟩

def correct (α : ℝ) (u : SphereFunction) : SphereFunction :=
  ⟨fun e => α * u e - (u e)^2/2, by fun_prop⟩

def scalarFI (g x : SphereFunction) := ∫ e, (x e)^2 / g e ∂surface

theorem scalar_integrable (hg : Positive g) (x : SphereFunction) :
    Integrable (fun e => (x e)^2 / g e) surface :=
  ((x.continuous.pow 2).div g.continuous (fun e => (hg e).ne')).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The frequency derivative enters as a multiple of the original equation. -/
structure Variation (b : Angular) (τ α : ℝ) (g x f y : SphereFunction) : Prop where
  regular : Regular g
  slope : Regular x
  base : ∀ e, g e + τ * drift b g e = f e
  change : ∀ e, x e + τ * (drift b x e + α * drift b g e) = y e

def excess (b : Angular) (α : ℝ) (hg : Positive g) (x : SphereFunction) (z : Directions) :=
  work b x (slope hg x) z + work b g (correct α (slope hg x)) z

theorem excess_integrable (hb : First b) (hg : Positive g) (hr : Regular g) (hx : Regular x₀)
    (α : ℝ) : Integrable (excess b α hg x₀) directions :=
  (work_integrable hb hx _).add (work_integrable hb hr _)

private theorem tangent {g x f y : ℝ} (hg : 0 < g) (hf : 0 < f) :
    x^2/g + 2 * ((y-x) * (x/g) - (f-g) * ((x/g)^2 / 2)) ≤ y^2/f := by
  have h := sq_nonneg (g*y-f*x)
  field_simp
  linarith only [h]

theorem scalar_comparison (hb : First b) (hg : Positive g) (hf : Positive f)
    (hv : Variation b τ α g x₀ f y₀) :
    scalarFI g x₀ + τ * (∫ z, excess b α hg x₀ z ∂directions) ≤ scalarFI f y₀ := by
  let u := slope hg x₀
  let v := correct α u
  have hx := tested_drift hb hv.slope u
  have hy := tested_drift hb hv.regular v
  have hi := scalar_integrable hg x₀
  have hj := scalar_integrable hf y₀
  have h₁ : (∫ z, excess b α hg x₀ z ∂directions) =
      2 * ∫ e, drift b x₀ e * u e + drift b g e * v e ∂surface := by
    unfold excess
    rw [integral_add (work_integrable hb hv.slope _) (work_integrable hb hv.regular _),
      hx.2,hy.2,integral_add hx.1 hy.1,mul_add]
  have hs : Integrable (fun e => drift b x₀ e * u e + drift b g e * v e) surface :=
    hx.1.add hy.1
  rw [scalarFI,scalarFI,h₁,← mul_assoc,← integral_const_mul,← integral_add hi
    (hs.const_mul _)]
  refine integral_mono (hi.add (hs.const_mul _)) hj fun e => ?_
  dsimp only
  refine le_trans (le_of_eq ?_) (tangent (x := x₀ e) (y := y₀ e) (hg e) (hf e))
  change (x₀ e)^2 / g e + τ * 2 * (drift b x₀ e * (x₀ e / g e) +
    drift b g e * (α * (x₀ e/g e) - (x₀ e / g e)^2/2)) = _
  rw [← hv.base e,← hv.change e]
  ring

end ParticleFI
end FengWangKac.Boltzmann
