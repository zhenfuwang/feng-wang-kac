import FengWangKac.BoltzmannRadialTraceEnvelope

/-! # The large drop paid by the radial envelope for the limiting solution -/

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

def large (f : Velocity → ℝ) (A ε R : ℝ) (x : Event) :=
  speed x.1 ^ A * excess f A ε R x

theorem large_nn (f : Velocity → ℝ) (A ε R : ℝ) (x : Event) :
    0 ≤ large f A ε R x := mul_nonneg (Real.rpow_nonneg (speed_nonneg _) _) (excess_nn _ _ _ _ _)

theorem large_meas (hf : Measurable f) (A ε R : ℝ) :
    Measurable (large f A ε R) :=
  ((continuous_speed.measurable.comp measurable_fst).pow_const _).mul (excess_meas hf _ _ _)

theorem law_change (b : Angular) (hf : Measurable f) (ha : γ+ A = -2) (ε R : ℝ) :
    (∫⁻ x, ENNReal.ofReal (large f A ε R x) ∂(full b γ).law) = lossIntegral b A ε R f := by
  rw [lossIntegral,Rate.law,Rate.law,lintegral_withDensity_eq_lintegral_mul _
    (full b γ).measurable.ennreal_ofReal (large_meas hf _ _ _).ennreal_ofReal,
    lintegral_withDensity_eq_lintegral_mul _ (full b (-2)).measurable.ennreal_ofReal
      (excess_meas hf _ _ _).ennreal_ofReal]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul ((full b γ).nonneg _),
    ← ENNReal.ofReal_mul ((full b (-2)).nonneg _)]
  apply congrArg ENNReal.ofReal
  by_cases hx : speed x.1 = 0
  · simp [full,isotropic,hx]
  have hp := (speed_nonneg x.1).lt_of_ne (Ne.symm hx)
  rw [full_eq hx,full_eq hx,large,← ha,Real.rpow_add hp]
  ring

theorem large_bound (hl : S.Limit φ u) (ht : 0 ≤ t)
    (hb : PowerAngles b β ν₀ (π/2) l D) (ha : ν₀ < A) (hg : γ+A = -2)
    (he : 0 < ε) (hu : ε ≤ 1/4) (hn : 0 < n) (hR : 0 < R)
    (hx : budget S φ t < ⊤) :
    Expected (full b γ).law (large (u t) A ε R)
      (errorPrice b A ε n * R^2 * (information f)^2 +
        defectPrice A ε l D n * (2*R^(-γ)) * (budget S φ t).toReal) := by
  have hm := (hl.density t ht).measurable
  have hp := error_nn he b A n
  have hd := defect_nn hb he A n
  have hw := loss_estimate hl ht hb ha he hu hn hR
  rw [← law_change b hm hg] at hw
  have hv : 0 ≤ defectPrice A ε l D n * (2*R^(-γ)) := by positivity
  rw [← ENNReal.ofReal_toReal hx.ne,← ENNReal.ofReal_mul hv,← ENNReal.ofReal_add
    (by positivity) (by positivity)] at hw
  have hh := ae_of_all (full b γ).law (large_nn (u t) A ε R)
  have hi : Integrable (large (u t) A ε R) (full b γ).law :=
    ⟨(large_meas hm _ _ _).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hh).mpr (hw.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hh,ENNReal.ofReal_le_ofReal_iff (by positivity)] at hw
  exact hw

end RadialTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
