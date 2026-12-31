import FengWangKac.BoltzmannRadialTraceAverage

/-! # Express radial penalties on the endpoints of a scattering arc -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RadialTrace
open Fisher RightPeak

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Comparison
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {P₂ : Powers γ ν₀ A}
variable {p₁' p₂' α₂ θ₂' θ₃ z'₀ z'₁ z'₂ J₀' a₂ a₃ u₁ u₂ F₀ F₂ F₃ G₀ G₂ G₃ h₂ h₃ : ℝ}
variable {U₀' : Frame} {S₀ : Shell} {x₁ : Event} {n₂ : ℕ}

def value (f : Velocity → ℝ) (S : Shell) (e : Direction) :=
  product f f (atDirection S e)

def radialSlope (γ : ℝ) (f : Velocity → ℝ) (S : Shell) (e : Direction) :=
  Radial.slope γ f (atDirection S e)

def radialCost (γ : ℝ) (f : Velocity → ℝ) (S : Shell) :=
  sectionAt (Radial.cost γ f) S

theorem radialCost_meas (hf : Measurable f) (γ : ℝ) (S : Shell) :
    Measurable (radialCost γ f S) :=
  (Radial.cost_meas hf γ).comp
    (((dir_cont S).measurable.comp measurable_fst).prodMk measurable_snd)

theorem radialCost_diag (γ : ℝ) (f : Velocity → ℝ) (S : Shell) (e : Direction) :
    radialCost γ f S (e,e) = 0 := by
  simp [radialCost,sectionAt,eventOf,Radial.cost,Fisher.remainder,after,before,
    Radial.square,Radial.ratio,mismatch]

theorem radialCost_nn (hf : PositiveDensity f) (γ : ℝ) (S : Shell) (p : Directions) :
    0 ≤ radialCost γ f S p := Radial.cost_nn hf _ _

theorem radialCost_bound (hf : PositiveDensity f) (hg : VerySoft γ)
    (S : Shell) (e d : Direction) :
    Radial.tax (value f S e) (value f S d) (radialSlope γ f S e) (radialSlope γ f S d) ≤
      (S.2:ℝ)^2 * radialCost γ f S (e,d) := by
  have h := Radial.cost_bound hf hg (atDirection S e,d)
    (by rw [speed_atDirection]; exact S.2.property)
  simp only [before,after,outgoing_atDirection,speed_atDirection] at h
  exact h

def arcCost (γ : ℝ) (f : Velocity → ℝ) (S : Shell) (s t : ℝ) (z : Arc) :=
  ENNReal.ofReal ((S.2:ℝ)^2) * ENNReal.ofReal (radialCost γ f S (edge s t z))

def radialPrice (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (S : Shell) (A l D : ℝ) :=
  ENNReal.ofReal ((S.2:ℝ)^2) * (ENNReal.ofReal (angularPrice A l D) *
    Fisher.circle b (radialCost γ f S))

theorem arcCost_meas (hf : Measurable f) (γ : ℝ) (S : Shell) (s t : ℝ) :
    Measurable (arcCost γ f S s t) :=
  measurable_const.mul (((radialCost_meas hf _ _).comp (edge_meas s t)).ennreal_ofReal)

theorem arcCost_bound (hf : Measurable f) (γ : ℝ) (S : Shell)
    (hb : PowerAngles b β ν₀ (π/2) l D) (ha : 0 < A) (h : t-s ∈ Icc (0:ℝ) 1) :
    surface univ * (∫⁻ z, arcCost γ f S s t z ∂arcLaw b A) ≤ radialPrice b γ f S A l D := by
  rw [radialPrice]
  unfold arcCost
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,mul_left_comm]
  exact mul_le_mul_left' (edge_bound hb ha (radialCost_meas hf γ S) (radialCost_diag γ f S) h) _

end RadialTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
