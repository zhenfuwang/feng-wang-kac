import FengWangKac.BoltzmannLorentzTraceRemainder

/-! # Distribution functions and dyadic Lorentz norms at large heights -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LorentzTrace
open CriticalTrace
open LocalMass LocalMass.Interior CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {π₁ : CapMass.Powers κ ν₀ j}
variable {P₃ : ℕ → ℝ} {d₂ b₁ V W₁ E Q Y₁ K₂ L₀ L₁ : ℝ}
open LocalMass.Kato

open MassTime (radius_pos radius_one twice)
variable {F₂ : Velocity → ℝ} {Y₂ U₂ V₂ L₂ : ℕ → ℝ} {R₂ C₂ H₂ A₂ : ℝ}
variable {W₂ : ℕ → ℝ} {N₂ : ℕ}

def high (F : Velocity → ℝ) (L : ℝ) := {v | L < F v}

structure Quantiles (F : Velocity → ℝ) (L : ℕ → ℝ) : Prop where
  nn : ∀ i, 0 ≤ L i
  dist : ∀ i, volume (high F (L i)) ≤ ENNReal.ofReal ((MassTime.radius i)^3)

def ordinate (κ : ℝ) (L : ℕ → ℝ) (i : ℕ) :=
  L i * (MassTime.radius i)^(3-κ)

def remainder (κ : ℝ) (F : Velocity → ℝ) (L : ℕ → ℝ) (i : ℕ) :=
  (∫ v in high F (L i), F v) / (MassTime.radius i)^κ

/-- Dyadic quantile test for the high part of L^(3/(3-κ),q).
Only sets of volume at most one enter the test. -/
def Lorentz (f : Velocity → ℝ) (κ : ℝ) (n : ℕ) (q : ℝ) :=
  ∃ L : ℕ → ℝ, Quantiles (Relaxation.weight n f) L ∧
    Summable (fun i => (ordinate κ L i)^q)

theorem Quantiles.shrink (h : Quantiles F₂ L₂) :
    Tendsto (fun i => volume (high F₂ (L₂ i))) atTop (𝓝 0) := by
  have hh := (ENNReal.continuous_ofReal.tendsto _).comp (MassTime.radius_limit.pow 3)
  have hh' : Tendsto (fun i => ENNReal.ofReal ((MassTime.radius i)^3)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,zero_pow (by decide : (3:ℕ) ≠ 0),ENNReal.ofReal_zero]
      using hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh'
    (fun _ => zero_le _) h.dist

theorem Quantiles.limit (h : Quantiles F₂ L₂) (hi : Integrable F₂)
    (hn : ∀ v, 0 ≤ F₂ v) (κ : ℝ) :
    Tendsto (fun i => (MassTime.radius i)^κ * remainder κ F₂ L₂ i) atTop (𝓝 0) := by
  have he := tendsto_setLIntegral_zero (s := fun i => high F₂ (L₂ i))
    ((hasFiniteIntegral_iff_ofReal (ae_of_all _ hn)).mp hi.hasFiniteIntegral).ne h.shrink
  have hh := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp he
  rw [ENNReal.toReal_zero] at hh
  refine hh.congr' (Eventually.of_forall fun i => ?_)
  simp only [Function.comp_apply,remainder, mul_div_cancel₀ _
    (Real.rpow_pos_of_pos (radius_pos i) κ).ne']
  rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn)
    hi.aestronglyMeasurable.restrict]

end LorentzTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
