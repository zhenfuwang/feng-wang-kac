import FengWangKac.BoltzmannCriticalScaling

/-! # The critical convolution estimate with a weighted high-density tail -/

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
namespace Critical

theorem Balance.point (h : Balance γ ν₀ ρ) (hr : 0 < r) (hχ : 0 ≤ χ) (hL : 0 ≤ L)
    (hf : PositiveDensity f) (hm : ∀ w, f w ≤ M) (v z : Velocity) :
    ‖z‖ ^ γ * f (v-z) ≤ f (v-z) + 8*L/bracket v^3 * localPower γ z +
      M*r^γ * (kernel γ ρ (r⁻¹ • z) + 2^χ/(M^ρ * bracket v^χ) * high χ ρ L f (v-z)) := by
  have hp := hf.pos (v-z)
  have hv := bracket_pos v
  have hM := hp.trans_le (hm _)
  have h₁ : 0 ≤ 8*L/bracket v^3 * localPower γ z :=
    mul_nonneg (by positivity) (localPower_nonneg _ _)
  have h₂ : 0 ≤ M*r^γ * (kernel γ ρ (r⁻¹ • z) + 2^χ/(M^ρ * bracket v^χ) * high χ ρ L f (v-z)) :=
    mul_nonneg (by positivity) (add_nonneg (kernel_nonneg _ _ _)
      (mul_nonneg (by positivity) (high_nonneg hf _ _ _ _)))
  by_cases hz : ‖z‖ < 1
  · by_cases hh : L ≤ bracket (v-z)^3 * f (v-z)
    · exact le_add_of_nonneg_of_le (add_nonneg hp.le h₁) ((h.rescale hr hp (hm _) z).trans
        (mul_le_mul_of_nonneg_left (add_le_add_left (high_bound hf hM hχ ρ hz hh) _)
          (by positivity)))
    refine le_add_of_le_of_nonneg (le_add_of_nonneg_of_le hp.le ?_) h₂
    rw [localPower,indicator_of_mem (show ‖z‖ ∈ Iio (1:ℝ) from hz),mul_comm (8*L/_)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [le_div_iff₀ (by positivity)]
    have hi := pow_le_pow_left₀ hv.le (neighbor v z hz) 3
    linarith only [mul_le_mul_of_nonneg_left hi hp.le,hh]
  exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (mul_le_of_le_one_left hp.le
    (Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_gt hz) (by linarith [h.soft.2]))) h₁) h₂

theorem Balance.loss (h : Balance γ ν₀ ρ) (hr : 0 < r) (hχ : 0 ≤ χ) (hL : 0 ≤ L)
    (hf : PositiveDensity f) (hc : Continuous f) (hm : ∀ w, f w ≤ M)
    (hh : Expected volume (high χ ρ L f) ε) (v : Velocity) :
    Continuation.loss γ f v ≤ 1 + 8*L/bracket v^3 * (∫ z, localPower γ z) +
      M*r^γ * (r^3 * (∫ z, kernel γ ρ z) + 2^χ/(M^ρ * bracket v^χ) * ε) := by
  have hp := (hf.pos v).trans_le (hm v)
  have hv := bracket_pos v
  have ha : Expected volume (fun z => f (v-z)) 1 :=
    ⟨(integrable_comp_sub_left _ v).mpr hf.integrable,by rw [integral_sub_left_eq_self,hf.mass]⟩
  have hw : Expected volume (fun z => high χ ρ L f (v-z)) ε :=
    ⟨(integrable_comp_sub_left _ v).mpr hh.integrable,
      by rw [integral_sub_left_eq_self]; exact hh.le⟩
  have hl : Expected volume (localPower γ) (∫ z, localPower γ z) :=
    ⟨h.soft.localPower_integrable,le_rfl⟩
  have hi := (ha.add (hl.scale (by positivity : 0 ≤ 8*L/bracket v^3))).add
    (((scaled_kernel h hr).add (hw.scale (by positivity : 0 ≤ 2^χ/(M^ρ * bracket v^χ)))).scale
      (by positivity : 0 ≤ M*r^γ))
  have hf' := hc.measurable
  exact (spinLaw_expected γ 0 (hf'.comp (measurable_const.sub measurable_id))
    (powerLaw_expected.mpr (hi.mono (by fun_prop)
      (fun z => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hf.pos _).le)
      (h.point hr hχ hL hf hm v)))).le

end Critical
end Continuation
end FengWangKac.Boltzmann
