import FengWangKac.BoltzmannHSEasDamped

/-! # Backward scalar comparison with a constant equilibrium and integrated error -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}

theorem damped_bound (hst : s ≤ t) (hv : LipschitzOnWith k₀ V₀ (Icc s t))
    (hu : ∀ a ∈ Icc s t, |V₀ a| ≤ 1) (hd : 0 ≤ d) (hY : 0 ≤ Y)
    (hi : IntegrableOn R₁ (Ioc s t))
    (hR : ∀ᵐ a ∂volume.restrict (Ioc s t), 0 ≤ R₁ a)
    (he : ∀ᵐ a ∂volume.restrict (Ioc s t), deriv V₀ a + d*V₀ a ≤ d*Y + R₁ a) :
    V₀ t ≤ Y + exp (-(d*(t-s)))*V₀ s + ∫ a in Ioc s t, R₁ a := by
  have hw := weighted_lip hv hu hd Y
  obtain ⟨hj,hh⟩ := integral_derivative_ae hst hw (lip_deriv hw)
  rw [intervalIntegral.integral_of_le hst] at hh
  have hk : (∫ a in Ioc s t, deriv (weighted V₀ Y d t) a) ≤ ∫ a in Ioc s t, R₁ a := by
    refine integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp hj) hi ?_
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at he hR ⊢
    filter_upwards [he,hR,ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae (lip_deriv hv)]
      with a ha h₀ ha' h₁
    rw [(weighted_deriv (h₁ ha') Y d t).deriv]
    have hh₀ : 0 ≤ attenuation d t a := (exp_pos _).le
    exact (mul_le_mul_of_nonneg_left (show deriv V₀ a + d*(V₀ a-Y) ≤ R₁ a by linarith)
      hh₀).trans (mul_le_of_le_one_left h₀ (attenuation_le hd ha'.2.le))
  rw [hh,weighted,weighted,attenuation,attenuation,sub_self,mul_zero,Real.exp_zero,
    one_mul,show d*(s-t) = -(d*(t-s)) by ring] at hk
  linarith only [hk,mul_nonneg (exp_pos (-(d*(t-s)))).le hY]

theorem scaled_bound (hst : s ≤ t) (hv : LipschitzOnWith k₀ V₀ (Icc s t))
    (hu : ∀ a ∈ Icc s t, |V₀ a| ≤ 1) (hd : 0 < d) (hδ : 0 < δ) (hY : 0 ≤ Y)
    (hi : IntegrableOn R₁ (Ioc s t))
    (hR : ∀ᵐ a ∂volume.restrict (Ioc s t), 0 ≤ R₁ a)
    (he : ∀ᵐ a ∂volume.restrict (Ioc s t), δ * deriv V₀ a + d*V₀ a ≤ R₁ a + Y) :
    V₀ t ≤ Y/d + exp (-(d*((t-s)/δ)))*V₀ s + (∫ a in Ioc s t, R₁ a)/δ := by
  have hj := hi.div_const δ
  have hz : ∀ᵐ a ∂volume.restrict (Ioc s t), 0 ≤ R₁ a/δ :=
    hR.mono fun _ ha => div_nonneg ha hδ.le
  have hh : ∀ᵐ a ∂volume.restrict (Ioc s t),
      deriv V₀ a + d/δ*V₀ a ≤ d/δ*(Y/d) + R₁ a/δ := by
    filter_upwards [he] with a ha
    field_simp
    linarith
  have ht := damped_bound hst hv hu (div_pos hd hδ).le (div_nonneg hY hd.le) hj hz hh
  rwa [integral_div,show d/δ*(t-s) = d*((t-s)/δ) by ring] at ht

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
