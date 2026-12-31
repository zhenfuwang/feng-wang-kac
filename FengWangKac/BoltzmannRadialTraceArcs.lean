import FengWangKac.BoltzmannRadialTraceDilation
import FengWangKac.BoltzmannRadialChain

/-! # Sampling subarcs of a scattering circle in a uniform frame -/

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

abbrev Arc := ℝ × Frame

def anglePower (b : Angular) (A : ℝ) :=
  (angleMeasure b).withDensity (fun θ => ENNReal.ofReal (θ^A))

def arcLaw (b : Angular) (A : ℝ) := (anglePower b A).prod uniformFrame

def point (t : ℝ) (z : Arc) := rotate z.2 (meridian (t*z.1))

def edge (s t : ℝ) (z : Arc) := (point s z,point t z)

theorem point_meas (t : ℝ) : Measurable (point t) :=
  rotate_measurable measurable_snd
    (meridian_continuous.measurable.comp (measurable_const.mul measurable_fst))

theorem edge_meas (s t : ℝ) : Measurable (edge s t) :=
  (point_meas s).prodMk (point_meas t)

theorem edge_unit (θ : ℝ) (U : Frame) : edge 0 1 (θ,U) = scatterPair θ U := by
  have h : meridian 0 = pole := Subtype.ext circle_zero
  simp only [edge,point,zero_mul,one_mul,h,scatterPair]

theorem edge_mean (s t θ : ℝ) (J : Directions → ℝ≥0∞) :
    (∫⁻ U, J (edge s t (θ,U)) ∂uniformFrame) =
      ∫⁻ U, J (scatterPair ((t-s)*θ) U) ∂uniformFrame := by
  have he : dot (meridian (s*θ)) (meridian (t*θ)) = dot pole (meridian ((t-s)*θ)) := by
    rw [dot_meridian]
    change ⟪FengWangKac.Boltzmann.circle (s*θ), FengWangKac.Boltzmann.circle (t*θ)⟫_ℝ = _
    rw [circle_inner,sub_mul,← neg_sub (t*θ),cos_neg]
  exact rotate_lintegral he (fun e d => J (e,d))

theorem power_meas (A : ℝ) : Measurable (fun θ : ℝ => ENNReal.ofReal (θ^A)) := by
  fun_prop

theorem arc_integral (b : Angular) (A : ℝ) {J : Arc → ℝ≥0∞} (hj : Measurable J) :
    (∫⁻ z, J z ∂arcLaw b A) =
      ∫⁻ θ, ENNReal.ofReal (θ^A) * ∫⁻ U, J (θ,U) ∂uniformFrame ∂angleMeasure b := by
  rw [arcLaw,lintegral_prod _ hj.aemeasurable,anglePower,
    lintegral_withDensity_eq_lintegral_mul _ (power_meas _) hj.lintegral_prod_right']
  rfl

end RadialTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
