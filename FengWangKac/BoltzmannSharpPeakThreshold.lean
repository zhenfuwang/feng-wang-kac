import FengWangKac.BoltzmannSharpPeakPrimitive

/-! # Critical time cost of an interval ending at a high peak -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
namespace SharpPeak
open Fisher.LocalCap Nested.Endpoint.Polynomial
open Viscosity
variable {I J W E U₀ H₀ D₀ R₀ t t₀ t₁ α₀ p₀ q₀ γ₃ Λ : ℝ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f} {i m₀ : ℕ}
open Peaks Smoothing
open Appendix.Regularized hiding height
variable {F B₀ : ℝ → ℝ}

theorem threshold (hp : 0 < p) (hq : p < q) (hst : s < t)
    (hf : ∀ r ∈ Icc s t, 0 < F r) (hc : ContinuousOn F (Icc s t))
    (he : ∀ r ∈ Icc s t, (F r)^(-p) ≤ D)
    (hi : p/2 * (∫ r in s..t, (F r)^(q-p)) ≤ D) :
    min 1 (p/2) * (t-s)^(p/q) ≤ D := by
  have h := sub_pos.mpr hst
  have hq' := hp.trans hq
  let X := (t-s)^(-1/q)
  have hx : 0 < X := by unfold X; positivity
  have ha : X^(-p) = (t-s)^(p/q) := by
    unfold X
    rw [← Real.rpow_mul h.le,show -1/q * -p = p/q by ring]
  have hb : (t-s)*X^(q-p) = (t-s)^(p/q) := by
    unfold X
    rw [← Real.rpow_mul h.le,show p/q = 1 + -1/q*(q-p) by field_simp; ring,
      Real.rpow_add h,Real.rpow_one]
  rcases le_total (X^(-p)) D with hl|hl
  · rw [ha] at hl
    exact (mul_le_of_le_one_left (by positivity) (min_le_left _ _)).trans hl
  have h₁ := (hc.rpow_const (p := q-p) (fun r hr => Or.inl (hf r hr).ne')).intervalIntegrable_of_Icc (μ := volume) hst.le
  have hh : (∫ _r in s..t, X^(q-p)) ≤ ∫ r in s..t, (F r)^(q-p) := by
    refine intervalIntegral.integral_mono_on hst.le intervalIntegrable_const h₁ fun r hr =>
      Real.rpow_le_rpow hx.le ?_ (sub_nonneg.mpr hq.le)
    exact (Real.rpow_le_rpow_iff_of_neg (hf r hr) hx (neg_neg_of_pos hp)).mp
      ((he r hr).trans hl)
  rw [intervalIntegral.integral_const,smul_eq_mul,hb] at hh
  exact (mul_le_mul (min_le_right _ _) hh (by positivity) (half_pos hp).le).trans hi

theorem left_drop (S : Scheme b γ f) (i n : ℕ) (G : ℝ)
    (hp : 0 < p) (hs : 0 ≤ s) (hst : s ≤ t)
    (hd : height (S.path n s)^(-p) +
      p/2*(∫ r in s..t, height (S.path n r)^(q-p)) ≤
      height (S.path n t)^(-p) + charge i S n G s t) :
    height (S.path n s)^(-p) ≤ height (S.path n t)^(-p) + charge i S n G s t := by
  refine le_trans (le_add_of_nonneg_right (mul_nonneg (half_pos hp).le
    (intervalIntegral.integral_nonneg hst fun r hr => ?_))) hd
  obtain ⟨_,_,_,_,_,hf⟩ := S.slice n (hs.trans hr.1)
  exact Real.rpow_nonneg (height_pos hf).le _

end SharpPeak
end FengWangKac.Boltzmann.Continuation.Partial
