import FengWangKac.BoltzmannHSEacGeometric

/-! # Uniform inequality for normalized local Fisher masses at all scales -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.LocalCap
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {v₀ v w x y z X Y Z U D' : Velocity} {d : ℝ} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : Pair} {b : Angular} {W : Pair → ℝ} {S : Shell}


namespace Nested.Endpoint
variable {H J G P Q V W' I k ι : ℝ}

variable {n i j : ℕ} {θ α μ e₀ R₀ : ℝ}
variable {F G' : Velocity → ℝ → ℝ} {ξ : ℕ → Velocity}

def score (b : Angular) (γ : ℝ) (f : Velocity → ℝ)
    (hb : b.Folded) (h : 0 < H) (K α r : ℝ) :=
  if hr : 0 < r then
    baseFee |K| α (1/(4*H)) r + Center.diss (windowLaw hb (mul_pos h hr)) γ f
  else 0

theorem normalized (hb : PowerAngles b β ν₀ (π/2) l D) (hu : ν₀ < 1)
    (K B : ℝ) (hm : 1 ≤ m) :
    ∃ Q ≥ (1:ℝ), ∃ G > (0:ℝ), ∀ ⦃γ c C a A L : ℝ⦄ ⦃f : Velocity → ℝ⦄, VerySoft γ →
      LogSlice f c C a A L → Expected volume (Relaxation.weight 2 f) K →
      Expected volume (fun v => f v^3) B → information f ≤ K →
      ∀ x, ‖x‖ ≤ m → ∀ H, ∀ hH : (1:ℝ) ≤ H, ∀ s > (0:ℝ),
        series (FisherAt f) ν₀ x s ≤ Q *
          (H*score b γ f hb.folded (zero_lt_one.trans_le hH) K ν₀ s +
            (series f (2+ν₀) x s + series f (2+ν₀) x (G*(H*s)))/H) := by
  obtain ⟨C₀,hC,E,hE,h⟩ := estimate hb hu K B
  have hE' := zero_lt_one.trans_le hE
  have hm' := zero_lt_one.trans_le hm
  let Q := 1+C₀*m^11
  have hQ : 1 ≤ Q := le_add_of_nonneg_right (by positivity)
  refine ⟨Q,hQ,1+E*m,by positivity,?_⟩
  intro γ c C a A L f hγ hf h₁ h₂ hi x hx H hH s hs
  have hh := zero_lt_one.trans_le hH
  have hp := zero_lt_one.trans_le hQ
  have h₃ := hb.exponent.1
  have h₄ := sub_pos.mpr hu
  have hm₁ := at_pos hf.density x (2+ν₀) hs
  have hm₂ := at_pos hf.density x (2+ν₀) (by positivity : 0 < (1+E*m)*(H*s))
  have hD := Center.diss_nonneg (windowLaw hb.folded (mul_pos hh hs)) γ hf.density
  have hd : 0 < 1/(4*H) := by positivity
  rw [score,dif_pos hs]
  by_cases he : H*s ≤ 1/4
  · have h₅ : s ≤ 1 := (le_mul_of_one_le_left hs.le hH).trans (by linarith)
    have hz : s^(1-ν₀) ≤ baseFee |K| ν₀ (1/(4*H)) s := by
      rw [baseFee,low_step h₄ hs h₅]
      exact le_add_of_nonneg_right (mul_nonneg (abs_nonneg _)
        (sub_nonneg.mpr (high_mono h₃ hd hs)))
    unfold series
    have h₆ : C₀*m^11 ≤ Q := le_add_of_nonneg_left zero_le_one
    refine (h hγ hf h₁ h₂ hi m hm x hx H hH s hs he).trans ?_
    exact mul_le_mul h₆ (add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add hz le_rfl) hh.le) le_rfl) (by positivity) hp.le
  have h₅ : 1/(4*H) ≤ s := by rw [div_le_iff₀ (by positivity)]; linarith
  have hz : |K| * s^(-ν₀) ≤ baseFee |K| ν₀ (1/(4*H)) s := by
    rw [baseFee,high_step h₃ hd h₅]
    exact le_add_of_nonneg_left (sub_nonneg.mpr (low_mono h₄ hs))
  have ht := (setIntegral_le_integral (fisherAt_int hf)
    (ae_of_all _ (fisherAt_pos hf.density)) (s := closedBall x s)).trans
    ((fisherAt_integral hf).trans_le (hi.trans (le_abs_self K)))
  have hw := (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ s^(-ν₀))).trans
    ((mul_comm _ _).trans_le (hz.trans (le_add_of_nonneg_right hD)))
  have hn := le_trans (by positivity : 0 ≤ |K| * s^(-ν₀)) (hz.trans (le_add_of_nonneg_right hD))
  unfold series
  exact hw.trans ((le_mul_of_one_le_left hn hH).trans
    ((le_add_of_nonneg_right (div_nonneg (add_nonneg hm₁ hm₂) hh.le)).trans
      (le_mul_of_one_le_left (by positivity) hQ)))

end Nested.Endpoint
end Fisher.LocalCap
end FengWangKac.Boltzmann
