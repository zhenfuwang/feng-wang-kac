import FengWangKac.BoltzmannRadialTraceArcs

/-! # Comparison of any subarc with the original angular integral -/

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

def angularPrice (A l D : ℝ) := (π/2)^A * (D/l)

theorem angularPrice_nn (hb : PowerAngles b β ν₀ (π/2) l D) (A : ℝ) :
    0 ≤ angularPrice A l D := by
  have hp := hb.lower_pos
  have hq := hb.upper_pos
  unfold angularPrice
  positivity

theorem circle_eq (b : Angular) {J : Directions → ℝ} (hm : Measurable J) :
    Fisher.circle b J = surface univ *
      ∫⁻ θ, ∫⁻ U, ENNReal.ofReal (J (scatterPair θ U)) ∂uniformFrame ∂angleMeasure b :=
  weighted_surface_pair b hm.ennreal_ofReal

theorem edge_bound (hb : PowerAngles b β ν₀ (π/2) l D) (ha : 0 < A)
    {J : Directions → ℝ} (hm : Measurable J) (hz : ∀ e, J (e,e) = 0)
    (h : t-s ∈ Icc (0:ℝ) 1) :
    surface univ * (∫⁻ z, ENNReal.ofReal (J (edge s t z)) ∂arcLaw b A) ≤
      ENNReal.ofReal (angularPrice A l D) * Fisher.circle b J := by
  rcases eq_or_lt_of_le h.1 with he|hp
  · have ht : t = s := by linarith
    subst t
    simp only [edge,hz,ENNReal.ofReal_zero,lintegral_zero,mul_zero,zero_le]
  let G := fun θ => ∫⁻ U, ENNReal.ofReal (J (scatterPair θ U)) ∂uniformFrame
  have hg : Measurable G :=
    (hm.ennreal_ofReal.comp measurable_scatterPair).lintegral_prod_right'
  have h₁ := angle_contract hb (show t-s ∈ Ioc (0:ℝ) 1 from ⟨hp,h.2⟩) hg
  rw [arc_integral b A (show Measurable (fun z => ENNReal.ofReal (J (edge s t z))) from
      (hm.comp (edge_meas s t)).ennreal_ofReal),circle_eq b hm,angularPrice,
    ENNReal.ofReal_mul (by positivity),mul_left_comm _ (surface univ),
    mul_assoc (ENNReal.ofReal ((π/2)^A))]
  refine mul_le_mul_left' (le_trans ?_ (mul_le_mul_left' h₁ _)) _
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [angleMeasure_range hb.folded] with θ hθ
  have hh := ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hθ.1.le hθ.2 ha.le)
  refine mul_le_mul' hh (le_of_eq ?_)
  exact edge_mean s t θ (fun p => ENNReal.ofReal (J p))

end RadialTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
