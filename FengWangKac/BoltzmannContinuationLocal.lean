import FengWangKac.BoltzmannContinuationExponents

/-! # Local interpolation of the singular kernel at a density maximum -/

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

theorem weighted_nonneg (hf : PositiveDensity f) (χ ρ : ℝ) (w : Velocity) :
    0 ≤ weighted χ ρ f w :=
  mul_nonneg (Real.rpow_nonneg (bracket_pos w).le _) (Real.rpow_nonneg (hf.pos w).le _)

theorem Scales.local_bound (E : Scales γ ν₀) (hf : PositiveDensity f) (hm : f w ≤ M)
    (z : Velocity) (hz : ‖z‖ < 1) :
    bracket w ^ 3 * (‖z‖ ^ γ * f w) ≤
      M ^ E.α * (weighted E.χ E.ρ f w + localPower E.κ z) := by
  have hw := hf.pos w
  have hb := bracket_pos w
  have ht := E.fraction
  have hi := blend (weighted_nonneg hf E.χ E.ρ w)
    (Real.rpow_nonneg (norm_nonneg z) E.κ) (show E.s ∈ Icc (0:ℝ) 1 from ⟨ht.1.le,ht.2.le⟩)
  rw [localPower,indicator_of_mem (show ‖z‖ ∈ Iio (1:ℝ) from hz)]
  refine le_trans ?_ (mul_le_mul (Real.rpow_le_rpow hw.le hm E.exponent.1.le) hi
    (by have := weighted_nonneg hf E.χ E.ρ w; positivity)
    (Real.rpow_nonneg (hw.le.trans hm) _))
  rw [weighted,Real.mul_rpow (Real.rpow_nonneg hb.le _) (Real.rpow_nonneg hw.le _),
    ← Real.rpow_mul hb.le,← Real.rpow_mul hw.le,← Real.rpow_mul (norm_nonneg z),
    E.speed,E.weight,Real.rpow_ofNat]
  have he : f w ^ (E.ρ * E.s) * f w ^ E.α = f w := by
    rw [← Real.rpow_add hw,E.density,Real.rpow_one]
  exact le_of_eq (by
    calc
      _ = bracket w ^ 3 * (‖z‖ ^ γ * (f w ^ (E.ρ * E.s) * f w ^ E.α)) := by rw [he]
      _ = _ := by ring)

theorem Scales.loss_point (E : Scales γ ν₀) (hγ : VerySoft γ)
    (hf : PositiveDensity f) (hm : ∀ w, f w ≤ M) (v z : Velocity) :
    ‖z‖ ^ γ * f (v-z) ≤ f (v-z) +
      (8*M^E.α / bracket v^3) * (weighted E.χ E.ρ f (v-z) + localPower E.κ z) := by
  have hv := bracket_pos v
  have hp := hf.pos (v-z)
  have hM := hp.trans_le (hm _)
  by_cases hz : ‖z‖ < 1
  · refine le_add_of_nonneg_of_le hp.le ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
    have he : bracket v ≤ 2 * bracket (v-z) := by
      have hh := bracket_le_dist_add v (v-z)
      rw [sub_sub_cancel] at hh
      linarith [bracket_ge_one (v-z)]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv.le he 3)
      (show 0 ≤ ‖z‖ ^ γ * f (v-z) by positivity)).trans ?_
    linarith only [E.local_bound hf (hm (v-z)) z hz]
  · refine le_add_of_le_of_nonneg (mul_le_of_le_one_left hp.le
      (Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_gt hz) (by linarith [hγ.2]))) ?_
    exact mul_nonneg (by positivity)
      (add_nonneg (weighted_nonneg hf _ _ _) (localPower_nonneg _ _))

end Continuation

end FengWangKac.Boltzmann
