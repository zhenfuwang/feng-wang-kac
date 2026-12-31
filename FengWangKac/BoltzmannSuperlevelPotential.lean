import FengWangKac.BoltzmannSuperlevelReversal

/-! # A sharp potential estimate for two subdensities at the same height -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {Z H : ℝ → ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}

open Fisher.Temporal

def coefficient (γ I M : ℝ) := (Morrey.price γ + I) * M^(-2-γ)

theorem coef_nn (γ M : ℝ) (hI : 0 ≤ I) (hM : 0 ≤ M) : 0 ≤ coefficient γ I M :=
  mul_nonneg (add_nonneg (Morrey.price_nonneg _) hI) (Real.rpow_nonneg hM _)

theorem clipped (hf : Density f) (hi : InverseBound f I) (hγ : VerySoft γ)
    (hM : 0 < M) (hg : Measurable g) (hn : ∀ v, 0 ≤ g v) (hd : ∀ v, g v ≤ f v)
    (hb : ∀ v, g v ≤ M) (w : Velocity) :
    Expected volume (fun v => ‖v-w‖^γ*g v) (coefficient γ I M) := by
  have hr := inv_pos.mpr hM
  have hy := (Morrey.scaled_price hγ hr).scale (show 0 ≤ M*(M⁻¹)^γ by positivity)
  have hx := expectedReflection hy w
  have hz := (hi w).scale (show 0 ≤ M^(-2-γ) by positivity)
  refine ((hx.add hz).mono (by fun_prop)
    (fun v => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hn _)) ?_).trans ?_
  · intro v
    by_cases hv : ‖w-v‖ < M⁻¹
    · rw [norm_sub_rev v]
      exact le_add_of_le_of_nonneg (Morrey.local_loss hr (hb v) hv γ)
        (mul_nonneg (by positivity) (mul_nonneg (inverse_nn _) (hf.nonneg v)))
    have hu := le_of_not_gt hv
    rw [norm_sub_rev] at hu
    have hp := hr.trans_le hu
    refine le_add_of_nonneg_of_le (mul_nonneg (by positivity) (localPower_nonneg _ _)) ?_
    have hm := Real.rpow_le_rpow_of_nonpos hr hu (show γ+2 ≤ 0 by linarith [hγ.2])
    rw [Real.inv_rpow hM.le,← Real.rpow_neg hM.le,show -(γ+2) = -2-γ by ring] at hm
    have he : ‖v-w‖^γ = ‖v-w‖^(γ+2)*inverse (v-w) := by
      rw [inverse,Real.rpow_add hp,Real.rpow_two,mul_assoc,mul_inv_cancel₀
        (pow_ne_zero _ hp.ne'),mul_one]
    rw [he,mul_assoc]
    exact mul_le_mul hm (mul_le_mul_of_nonneg_left (hd _) (inverse_nn _))
      (mul_nonneg (inverse_nn _) (hn _)) (by positivity)
  have he : M*(M⁻¹)^γ*(M⁻¹)^3 = M^(-2-γ) := by
    rw [Real.inv_rpow hM.le,← Real.rpow_neg hM.le,mul_comm M,← Real.rpow_add_one hM.ne',
      ← Real.rpow_natCast,Real.inv_rpow hM.le,← Real.rpow_neg hM.le,← Real.rpow_add hM]
    ring_nf
  rw [← mul_assoc,he]
  exact le_of_eq (by unfold coefficient; ring)

def weightedPair (γ : ℝ) (f g : Velocity → ℝ) (p : Pair) := f p.1 * (‖p.2-p.1‖^γ*g p.2)

theorem pair_bound (hf : Density f) (hi : InverseBound f I) (hγ : VerySoft γ)
    (hM : 0 < M) (hg : Measurable g) (hn : ∀ v, 0 ≤ g v) (hd : ∀ v, g v ≤ f v)
    (hb : ∀ v, g v ≤ M) (hm : Measurable ψ) (hp : ∀ v, 0 ≤ ψ v) (hy : Integrable ψ) :
    Expected volume (weightedPair γ ψ g) (coefficient γ I M*(∫ v, ψ v)) := by
  have hI : 0 ≤ I := (integral_nonneg (μ := volume) (fun v =>
    mul_nonneg (inverse_nn (v-0)) (hf.nonneg v))).trans (hi 0).le
  have hh : Expected volume ψ (∫ v, ψ v) := ⟨hy,le_rfl⟩
  refine Fisher.Temporal.joint (by unfold weightedPair; fun_prop)
    (fun p => mul_nonneg (hp _) (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hn _)))
    (hh.scale (coef_nn γ M hI hM.le)) (ae_of_all _ fun v => ?_)
  rw [mul_comm]
  exact (clipped hf hi hγ hM hg hn hd hb v).scale (hp v)

end Superlevel
end FengWangKac.Boltzmann.Continuation.Viscosity
