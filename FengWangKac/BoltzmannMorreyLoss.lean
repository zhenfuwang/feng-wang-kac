import FengWangKac.BoltzmannMorreyDyadic

/-! # The singular loss controlled by local masses and peak height -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}
variable {t ρ η κ μ₀ χ ζ τ₀ θ₀ θ₁ a₁ δ₀ δ₁ e₀ e₁ : ℝ}
namespace Morrey

def price (γ : ℝ) := ∫ z, localPower γ z

theorem price_nonneg (γ : ℝ) : 0 ≤ price γ := integral_nonneg (localPower_nonneg γ)

theorem scaled_price (hγ : VerySoft γ) (hr : 0 < r) :
    Expected volume (fun z : Velocity => localPower γ (r⁻¹ • z)) (r^3 * price γ) := by
  refine ⟨hγ.localPower_integrable.comp_smul (inv_ne_zero hr.ne'),?_⟩
  rw [Measure.integral_comp_smul_of_nonneg volume (localPower γ) _ (hR := (inv_pos.mpr hr).le),
    smul_eq_mul,price]
  simp only [Velocity,finrank_euclideanSpace_fin,inv_pow,inv_inv,le_refl]

theorem local_loss (hr : 0 < r) (hm : X ≤ M) (hz : ‖z‖ < r) (γ : ℝ) :
    ‖z‖ ^ γ * X ≤ M * r ^ γ * localPower γ (r⁻¹ • z) := by
  have hh : ‖r⁻¹ • z‖ ∈ Iio (1:ℝ) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),mem_Iio,inv_mul_lt_iff₀ hr,mul_one]
    exact hz
  rw [localPower,indicator_of_mem hh,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
    Real.mul_rpow (inv_nonneg.mpr hr.le) (norm_nonneg z),Real.inv_rpow hr.le]
  have ht : 0 < r^γ := by positivity
  apply (mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg (norm_nonneg z) γ)).trans_eq
  field_simp

theorem loss_estimate (hγ : VerySoft γ) (he : γ + κ = -ν₀) (hν : 0 < ν₀)
    (hf : PositiveDensity f) (hc : Continuous f) (hs : 0 < s₀) (hη : 0 ≤ η)
    (hm : ∀ t, 0 < t → t ≤ s₀ → mass v t f ≤ η*t^κ)
    (hr : 0 < r) (hM : ∀ w, f w ≤ M) :
    loss γ f v ≤ M*r^γ * (r^3 * price γ) + shells κ ν₀ * η * r^(-ν₀) + (s₀/2)^γ := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (s₀/2/r) (by norm_num : (1:ℝ)<2)
  have hp := (hf.pos v).trans_le (hM _)
  have hi := sum hγ he hν hf hc hs hη hm hr ((div_lt_iff₀ hr).mp hn).le
    ((scaled_price hγ hr).scale (by positivity : 0 ≤ M*r^γ))
    (fun _ => mul_nonneg (by positivity) (localPower_nonneg _ _))
    (fun z hz => local_loss hr (hM _) hz γ)
  exact (spinLaw_expected γ 0 (hc.measurable.comp (measurable_const.sub measurable_id))
    (powerLaw_expected.mpr hi)).le

end Morrey
end Continuation
end FengWangKac.Boltzmann
