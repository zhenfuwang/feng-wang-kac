import FengWangKac.BoltzmannRadialTraceMeter

/-! # Uniform control of the angular measure under contractions -/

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

local notation "sector" => Ioc (0:ℝ) (π/2)

theorem sector_step (ha : α ∈ Ioc (0:ℝ) 1) (ht : t ∈ sector) : α*t ∈ sector :=
  ⟨mul_pos ha.1 ht.1,(mul_le_of_le_one_left ht.1.le ha.2).trans ht.2⟩

theorem sector_lintegral (ha : α ∈ Ioc (0:ℝ) 1) {G : ℝ → ℝ≥0∞} (hm : Measurable G) :
    (∫⁻ t in sector, ENNReal.ofReal α * G (α*t)) ≤ ∫⁻ t in sector, G t := by
  have he := Real.smul_map_volume_mul_left ha.1.ne'
  rw [abs_of_pos ha.1] at he
  have hr : (∫⁻ t, ENNReal.ofReal α * (sector).indicator G (α*t)) = ∫⁻ t in sector, G t := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hh := lintegral_map (μ := (volume : Measure ℝ))
      (hm.indicator (show MeasurableSet sector from measurableSet_Ioc))
      (show Measurable (fun t => α*t) by fun_prop)
    rw [← hh]
    rw [← smul_eq_mul,← lintegral_smul_measure,he,lintegral_indicator measurableSet_Ioc]
  rw [← hr]
  refine le_trans ?_ (setLIntegral_le_lintegral sector _)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact le_of_eq (by rw [indicator_of_mem (sector_step ha ht)])

theorem beta_step (hb : PowerAngles b β ν₀ (π/2) l D)
    (ha : α ∈ Ioc (0:ℝ) 1) (ht : t ∈ sector) :
    β t ≤ D/l*(α*β (α*t)) := by
  have h₁ := ha.1
  have h₂ := ht.1
  have h := hb.lower _ (sector_step ha ht)
  have hm := hb.lower_pos
  have hn := hb.upper_pos
  refine (hb.upper _ ht).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h ha.1.le) (by positivity)))
  rw [Real.mul_rpow h₁.le h₂.le,rpow_sub h₁,rpow_neg_one]
  have he := Real.rpow_le_one h₁.le ha.2 hb.exponent.1.le
  field_simp
  exact he

theorem angle_contract (hb : PowerAngles b β ν₀ (π/2) l D)
    (ha : α ∈ Ioc (0:ℝ) 1) {G : ℝ → ℝ≥0∞} (hm : Measurable G) :
    (∫⁻ t, G (α*t) ∂angleMeasure b) ≤ ENNReal.ofReal (D/l) * ∫⁻ t, G t ∂angleMeasure b := by
  have he := hb.marginal
  rw [Measure.restrict_eq_self_of_ae_mem (angleMeasure_range hb.folded)] at he
  have hp := hb.upper_pos
  have hl := hb.lower_pos
  rw [he,lintegral_withDensity_eq_lintegral_mul _ hb.measurable.ennreal_ofReal
    (show Measurable (fun t => G (α*t)) by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ hb.measurable.ennreal_ofReal hm]
  have hi := sector_lintegral ha (hb.measurable.ennreal_ofReal.mul hm)
  refine le_trans ?_ (mul_le_mul_left' hi (ENNReal.ofReal (D/l)))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hh := ENNReal.ofReal_le_ofReal (beta_step hb ha ht)
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul ha.1.le] at hh
  simp only [Pi.mul_apply]
  simpa only [mul_assoc] using mul_le_mul_right' hh (G (α*t))

end RadialTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
