import FengWangKac.BoltzmannRadialTraceBand

/-! # Controlling large product drops by Fisher information and radial dissipation -/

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

def lossIntegral (b : Angular) (A ε R : ℝ) (f : Velocity → ℝ) :=
  ∫⁻ x, ENNReal.ofReal (excess f A ε R x) ∂(full b (-2)).law

theorem band (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ (π/2) l D) (ha : ν₀ < α) (he : 0 < ε)
    (hu : ε ≤ 1/4) (hn : 0 < n) (S : Shell) (R : ℝ) :
    ENNReal.ofReal ((S.2:ℝ)^(-2:ℝ)) * Fisher.circle b (sectionAt (excess f α ε R) S) ≤
      ENNReal.ofReal (errorPrice b α ε n * R^2) * kineticBill f S +
      ENNReal.ofReal (defectPrice α ε l D n * R^(-γ)) * radialBill b γ f S := by
  by_cases hs : (S.2:ℝ) ≤ R
  · rw [shell_excess hf.continuous.measurable S hb.folded α ε hs]
    exact (mul_le_mul_left' (grid_integral hf hγ S hb ha hn he hu) _).trans
      (priced hb hγ he hn f α S hs)
  have hx : sectionAt (excess f α ε R) S = fun _ => 0 := by
    funext p
    simp [sectionAt,excess,eventOf,hs]
  simp [hx,Fisher.circle]

theorem radialBill_eq (hf : LogSlice f c C a A L) (hγ : VerySoft γ) (hb : b.Folded) :
    (∫⁻ S, radialBill b γ f S ∂shells) = ENNReal.ofReal (Radial.diss b γ f) := by
  rw [Radial.diss,ofReal_integral_eq_lintegral_ofReal (Radial.cost_int hf hb hγ)
    (ae_of_all _ (Radial.cost_nn hf.density _)),
    shell_integral b γ (Radial.cost_meas hf.continuous.measurable _)]
  rfl

theorem static_bound (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hi : information f ≤ H) (hb : PowerAngles b β ν₀ (π/2) l D)
    (ha : ν₀ < α) (he : 0 < ε) (hu : ε ≤ 1/4) (hn : 0 < n) (R : ℝ) :
    lossIntegral b α ε R f ≤
      ENNReal.ofReal (errorPrice b α ε n * R^2 * H^2) +
      ENNReal.ofReal (defectPrice α ε l D n * R^(-γ)) *
        ENNReal.ofReal (Radial.diss b γ f) := by
  rw [lossIntegral,shell_integral b (-2) (excess_meas hf.continuous.measurable _ _ _)]
  refine le_trans (lintegral_mono (μ := shells) (band hf hγ hb ha he hu hn · R)) ?_
  have hm : Measurable (fun S => ENNReal.ofReal (errorPrice b α ε n * R^2) *
      kineticBill f S) := measurable_const.mul (kineticBill_meas hf)
  rw [lintegral_add_left hm,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,radialBill_eq hf hγ hb.folded,
    ENNReal.ofReal_mul (mul_nonneg (error_nn he b α n) (sq_nonneg R))]
  exact add_le_add (mul_le_mul_left' (kineticBill_bound hf hi) _) le_rfl

end RadialTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
