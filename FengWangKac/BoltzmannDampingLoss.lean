import FengWangKac.BoltzmannDampingFrequency

/-! # A loss bound uniform in the peak height at sufficiently small L1 distance -/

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
namespace Damping

variable {γ₀ γ₁ γ₂ : ℝ}

def allowance (γ₁ P C : ℝ) :=
  8*(P + C*(∫ z, localPower γ₁ z) + 1 + 1)

theorem Split.loss (h : Split γ₀ γ₁ n α) (hγ : VerySoft γ) (he : γ₀ ≤ γ)
    (hN : 0 < K) (hs : Expected volume (Stability.surplus γ₁ K) (1/M))
    (hf : PositiveDensity f) (hc : Continuous f)
    (hw : Expected volume (Relaxation.weight n f) B)
    (hg : Integrable g) (hp : ∀ y, 0 ≤ g y) (hC : ∀ y, g y ≤ C) (hm : ∀ y, f y ≤ M)
    (hl : velocityL1 f g ≤ 1/K) (v : Velocity) :
    Continuation.loss γ f v ≤ allowance γ₁ B C / bracket v ^ (-γ) := by
  have hv := bracket_pos v
  have hM := (hf.pos v).trans_le (hm _)
  have ha : Expected volume (fun z => Relaxation.weight n f (v-z)) B :=
    ⟨(integrable_comp_sub_left _ v).mpr hw.integrable,by rw [integral_sub_left_eq_self]; exact hw.le⟩
  have hb : Expected volume (fun z => |f (v-z) - g (v-z)|) (1/K) := by
    refine ⟨(integrable_comp_sub_left (fun z => |f z - g z|) v).mpr
      (hf.integrable.sub' hg).abs, ?_⟩
    rw [integral_sub_left_eq_self (fun z => |f z - g z|)]
    exact hl
  have hk : Expected volume (localPower γ₁) (∫ z, localPower γ₁ z) :=
    ⟨h.exponent.localPower_integrable,le_rfl⟩
  have hu := (((ha.add (hk.scale ((hp 0).trans (hC 0)))).add (hb.scale hN.le)).add
    (hs.scale hM.le)).scale (show 0 ≤ 8 / bracket v ^ (-γ) by positivity)
  have hi : Expected (powerLaw γ) (fun z => f (v-z))
      (allowance γ₁ B C / bracket v ^ (-γ)) := by
    rw [powerLaw_expected,allowance,← div_mul_eq_mul_div]
    rw [mul_one_div_cancel hN.ne', mul_one_div_cancel hM.ne'] at hu
    refine hu.mono (by fun_prop)
      (fun z => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hf.pos _).le) ?_
    intro z
    rw [div_mul_eq_mul_div,le_div_iff₀' (by positivity),← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (h.weighted hγ he v z) (hf.pos _).le).trans ?_
    rw [mul_assoc,add_mul,Relaxation.weight]
    have hx := local_sub hN (hf.pos (v-z)).le (hp (v-z)) (hm (v-z)) (hC (v-z)) γ₁ z
    exact mul_le_mul_of_nonneg_left (by linarith only [hx]) (by norm_num)
  exact (spinLaw_expected γ 0 (hc.measurable.comp (measurable_const.sub measurable_id)) hi).le

theorem Split.near (h : Split γ₀ γ₁ n α) (hM : 0 < M) (B C : ℝ) :
    ∃ η > 0, ∀ ⦃γ⦄ ⦃f g : Velocity → ℝ⦄, VerySoft γ → γ₀ ≤ γ →
      PositiveDensity f → Continuous f → Expected volume (Relaxation.weight n f) B →
      Integrable g → (∀ y, 0 ≤ g y) → (∀ y, g y ≤ C) → (∀ y, f y ≤ M) →
      velocityL1 f g ≤ η → ∀ v, Continuation.loss γ f v ≤ allowance γ₁ B C / bracket v ^ (-γ) := by
  obtain ⟨K,hK,hk⟩ := Stability.small_surplus h.exponent (one_div_pos.mpr hM)
  exact ⟨1/K,by positivity, fun _ _ _ hγ he => h.loss hγ he hK hk⟩

end Damping
end Continuation
end FengWangKac.Boltzmann
