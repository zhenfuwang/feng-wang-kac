import FengWangKac.BoltzmannAppendixFluxBoundary

/-! # Integration by parts in the singular radial and angular variables -/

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

theorem radial_zero {g : ℝ → ℝ} (hi : Integrable g (radialLaw γ))
    (hp : IntegrableOn (fun r : ℝ => r^(γ+2) * g r) (Ioi 0) →
      (∫ r in Ioi (0:ℝ), r^(γ+2) * g r) = 0) : (∫ r, g r ∂radialLaw γ) = 0 := by
  by_cases hs : surface univ = 0
  · simp [radialLaw,hs]
  have hm : Measurable (fun r : ℝ => ENNReal.ofReal (r^(γ+2))) := by fun_prop
  have hf : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), ENNReal.ofReal (r^(γ+2)) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [radialLaw,integrable_smul_measure hs (measure_ne_top _ _),
    integrable_withDensity_iff_integrable_smul' hm hf] at hi
  have h₀ : (fun r : ℝ => (ENNReal.ofReal (r^(γ+2))).toReal • g r) =ᵐ[volume.restrict (Ioi 0)]
      (fun r => r^(γ+2)*g r) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with r hr
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (le_of_lt hr) _),smul_eq_mul]
  rw [radialLaw,integral_smul_measure,integral_withDensity_eq_integral_toReal_smul hm hf,
    integral_congr_ae h₀,hp (hi.congr h₀),smul_zero]

/-- The radial derivative of the flux integrates to zero. The condition at zero
uses the full range of exponents strictly above minus three. -/
theorem spin_parts (hΦ : RegularField Φ) (hγ : VerySoft γ) (hξ : ‖ξ‖ = 1)
    (hd : Damped Φ v) (hi : Integrable (divergence Φ γ v ξ) (spinLaw γ)) :
    (∫ x, divergence Φ γ v ξ x ∂spinLaw γ) = 0 := by
  rw [spinLaw] at hi ⊢
  rw [integral_prod _ hi]
  refine radial_zero hi.integral_prod_left fun hj => ?_
  have he := integral_Ioi_of_hasDerivAt_of_tendsto (hd.origin hγ hξ)
    (fun r hr => potential_derivative hΦ γ v ξ (show 0 < r from hr)) hj (hd.infinity hγ hξ)
  simpa only [flux_zero,sub_zero] using he

theorem spin_transfer (hΦ : RegularField Φ) (hγ : VerySoft γ) (hξ : ‖ξ‖ = 1)
    (hd : Damped Φ v) {P Q : Spin → ℝ}
    (hp : Integrable P (spinLaw γ)) (hq : Integrable Q (spinLaw γ))
    (he : ∀ x : Spin, 0 < x.1 → Q x - P x = divergence Φ γ v ξ x) :
    (∫ x, P x ∂spinLaw γ) = ∫ x, Q x ∂spinLaw γ := by
  have hh : (fun x => Q x - P x) =ᵐ[spinLaw γ] divergence Φ γ v ξ :=
    (spinLaw_pos γ).mono he
  have hi := (hq.sub hp).congr hh
  have h := spin_parts hΦ hγ hξ hd hi
  rw [← integral_congr_ae hh,integral_sub hq hp,sub_eq_zero] at h
  exact h.symm

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
