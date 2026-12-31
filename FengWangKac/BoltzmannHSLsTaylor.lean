import FengWangKac.BoltzmannHSLsHolder

/-! # Quantitative first-order expansion of the velocity density -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory LongTime Appendix
open Sharp.Sobolev

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {q : ℝ → Velocity → ℝ} {γ' : ℝ}
variable {G J H : Velocity → Velocity} {Gs : ℕ → Velocity → Velocity}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {μ' : Measure Ω'}
variable {V W : Ω → Velocity} {Vs Ws : ℕ → Ω → Velocity}
variable {𝒰 : Ultrafilter ℕ}

variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}


open Appendix.Regularized

variable {W₀ : Rate} {F F' : Event → ℝ} {X₀ : Spin}
variable {V₀ : Event} {M₀ : ℝ≥0∞}


namespace Modulus

variable {S : Scheme b γ f} (h : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
  (hν : ν₀ < 1)
include h hb hν

theorem expansion (ht : 0 ≤ t) (hs : 0 ≤ s) :
    ‖embed (u t) - embed (u s) - (t-s) • embed (flux b γ (u s))‖ ≤
      holderConstant b γ f D ν₀ * |t-s|^(2-ν₀) := by
  have hc : 0 ≤ holderConstant b γ f D ν₀ := holder_nonneg hb.upper_pos ⟨hb.exponent.1,hν⟩
  have hf := flux_integrable (h.difference_integrable hs)
  have hx (r : ℝ) (hr : 0 ≤ r) (hr' : |r-s| ≤ |t-s|) :
      velocityL1 (flux b γ (u r)) (flux b γ (u s)) ≤
        holderConstant b γ f D ν₀ * |t-s|^(1-ν₀) :=
    (flux_holder h hb hν hr hs).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) hr' (sub_pos.mpr hν).le) hc)
  have he : holderConstant b γ f D ν₀ * |t-s|^(1-ν₀) * |t-s| =
      holderConstant b γ f D ν₀ * |t-s|^(2-ν₀) := by
    by_cases hst : t = s
    · simp [hst,Real.zero_rpow (show 2-ν₀ ≠ 0 by linarith)]
    rw [mul_assoc,← Real.rpow_add_one (abs_ne_zero.mpr (sub_ne_zero.mpr hst)),
      show 1-ν₀+1 = 2-ν₀ by ring]
  rw [← he]
  rcases le_total s t with hst|hst
  · conv_rhs => rhs;rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact StrongLimit.remainder h hs hst hf fun r hr => hx _ (hs.trans hr.1.le)
      (by rw [abs_of_nonneg (sub_nonneg.mpr hr.1.le),abs_of_nonneg (sub_nonneg.mpr hst)]
          exact sub_le_sub_right hr.2 _)
  conv_rhs => rhs;rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hst)]
  rw [← norm_neg,neg_sub,← neg_sub s t,neg_smul,← neg_sub (embed (u s)) (embed (u t)),
    neg_sub_neg,abs_neg,abs_sub_comm s t]
  exact StrongLimit.remainder h ht hst hf fun r hr => hx _ (ht.trans hr.1.le)
    (by rw [abs_of_nonpos (sub_nonpos.mpr hr.2),abs_of_nonpos (sub_nonpos.mpr hst)]
        linarith [hr.1])

end Modulus

end Continuation.Viscosity
end FengWangKac.Boltzmann
