import FengWangKac.BoltzmannContinuationCollision

/-! # Localizing the recoil contribution near a velocity maximum -/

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

def localPart (v : Velocity) (r : ℝ) (f : Velocity → ℝ) :=
  (Metric.closedBall v r).indicator f

def mass (v : Velocity) (r : ℝ) (f : Velocity → ℝ) :=
  ∫ w, localPart v r f w

theorem local_expected (hf : PositiveDensity f) (v : Velocity) (r : ℝ) :
    Expected volume (localPart v r f) (mass v r f) :=
  ⟨hf.integrable.indicator measurableSet_closedBall,le_rfl⟩

theorem local_measurable (hc : Continuous f) (v : Velocity) (r : ℝ) :
    Measurable (localPart v r f) := hc.measurable.indicator measurableSet_closedBall

theorem local_nonneg (hf : PositiveDensity f) (v : Velocity) (r : ℝ) (w : Velocity) :
    0 ≤ localPart v r f w :=
  indicator_nonneg (fun z _ => (hf.pos z).le) _

theorem clip (hM : 0 < M) (hR : 0 < R) (hY : 0 ≤ Y)
    (hZ : z₀ ∈ Icc 0 M) (hW : 0 ≤ x₀) (hU : 0 ≤ U) (h : X ≤ R → x₀ ≤ U)
    (hB : 0 ≤ B) (he : X ≤ R → B = z₀) :
    x₀*Y ≤ (2*U/M)*((M-z₀)*Y) +
      (1/R^2) * (x₀*(X^2*Y) + x₀*Y^3) + (2*R/M) * (x₀*B) := by
  have hz := hZ.1
  have hd := sub_nonneg.mpr hZ.2
  have ha : 0 ≤ (2*U/M)*((M-z₀)*Y) := by positivity
  have hb : 0 ≤ (1/R^2) * (x₀*(X^2*Y) + x₀*Y^3) := by positivity
  have hc : 0 ≤ (2*R/M) * (x₀*B) := by positivity
  by_cases hh : X ≤ R ∧ Y ≤ R
  · by_cases hi : z₀ ≤ M/2
    · refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg ?_ hb) hc
      rw [div_mul_eq_mul_div,le_div_iff₀ hM]
      have hj := mul_le_mul (h hh.1) (show M ≤ 2*(M-z₀) by linarith) hM.le hU
      linarith only [mul_le_mul_of_nonneg_right hj hY]
    · refine le_add_of_nonneg_of_le (add_nonneg ha hb) ?_
      rw [div_mul_eq_mul_div,le_div_iff₀ hM,he hh.1]
      linarith only [mul_le_mul_of_nonneg_left (mul_le_mul hh.2
        (show M ≤ 2*z₀ by linarith) hM.le hR.le) hW]
  · refine le_add_of_le_of_nonneg (le_add_of_nonneg_of_le ha ?_) hc
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    have hp : R^2 ≤ X^2 + Y^2 := by
      rcases not_and_or.mp hh with hx|hy
      · exact le_add_of_le_of_nonneg (pow_le_pow_left₀ hR.le (le_of_not_ge hx) _) (sq_nonneg _)
      exact le_add_of_nonneg_of_le (sq_nonneg _) (pow_le_pow_left₀ hR.le (le_of_not_ge hy) _)
    linarith only [mul_le_mul_of_nonneg_left hp (mul_nonneg hW hY)]

def span (R : ℝ) := 4*(1+R)

theorem span_one (hR : 0 < R) : 1 ≤ span R := by unfold span; linarith

theorem recoil_local (hs : FoldAngle s) (ha : s ≤ 2*r) (hR : 0 < R) (v : Velocity) (x : Spin)
    (hx : bracket (partner v x) ≤ R) :
    v + recoil s x ∈ Metric.closedBall v (span R * bracket v * r) := by
  have h := norm_sub_le v (partner v x)
  rw [partner,sub_sub_cancel,spoke_norm] at h
  change |x.1| ≤ ‖v‖ + ‖partner v x‖ at h
  have ht : |x.1| ≤ (1+R) * bracket v := by
    linarith only [h,hx,norm_le_bracket v,norm_le_bracket (partner v x),
      mul_le_mul_of_nonneg_left (bracket_ge_one v) hR.le]
  have hh : 2 * sin s ≤ 4*r := by
    linarith only [Real.sin_le hs.1.le,ha]
  have hr : 0 ≤ r := by linarith [hs.1]
  rw [Metric.mem_closedBall,dist_comm,dist_self_add_right]
  exact (hs.recoil_le x).trans ((mul_le_mul hh ht (abs_nonneg _) (by positivity)).trans_eq
    (by unfold span; ring))

end Morrey
end Continuation
end FengWangKac.Boltzmann
