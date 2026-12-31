import FengWangKac.BoltzmannHSEnAbsorb

/-! # Sharp local Fisher and mass growth with a linear dissipation cost -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.LocalCap
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {v₀ v w x y z X Y Z U D' : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : Pair} {b : Angular} {W : Pair → ℝ} {S : Shell}


namespace Nested
variable {H J G P Q V W' I j k ι : ℝ}

theorem scale_cost (hC : 0 < C) (hm : 1 ≤ m) (hM : 0 < M) (hD : 0 ≤ D) (K : ℝ) :
    2*((C*m^11+4*|K|)*(1+2*(C*m^11)*M)*(1+D)) ≤
      2*((C+4*|K|)*(1+2*C*M))*m^22*(1+D) := by
  have h₀ := zero_lt_one.trans_le hm
  have h₁ : C*m^11+4*|K| ≤ (C+4*|K|)*m^11 := by
    rw [add_mul]
    exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hm))
  have h₂ : 1+2*(C*m^11)*M ≤ (1+2*C*M)*m^11 := by
    linarith only [one_le_pow₀ (n := 11) hm]
  calc
    _ ≤ 2*((C+4*|K|)*m^11*((1+2*C*M)*m^11)*(1+D)) := by gcongr
    _ = _ := by ring

/-- A linear-in-dissipation bound at the full angular exponent, with no
loss in the radius. The constant is uniform over all very soft powers. -/
theorem sharp (hb : PowerAngles b β ν₀ (π/2) l D) (hu : ν₀ < 1) (K B : ℝ) :
    ∃ P > (0:ℝ), ∀ ⦃γ c C a A L : ℝ⦄ ⦃f : Velocity → ℝ⦄, VerySoft γ →
      LogSlice f c C a A L → Expected volume (Relaxation.weight 2 f) K →
      Expected volume (fun v => f v^3) B → information f ≤ K →
      ∀ m ≥ (1:ℝ), ∀ x, ‖x‖ ≤ m → ∀ r > (0:ℝ),
        (∫ v in closedBall x r, FisherAt f v) ≤
          P*m^22*(1+Center.diss b γ f)*r^ν₀ ∧
        (∫ v in closedBall x r, f v) ≤
          P*m^22*(1+Center.diss b γ f)*r^(2+ν₀) := by
  obtain ⟨Q,hQ,h⟩ := estimate hb hu K B
  obtain ⟨N,hN,hj⟩ := mass_growth hb.exponent.1 hu
  let R := 2*((Q+4*|K|)*(1+2*Q*N))
  have hR : 0 < R := by unfold R; positivity
  refine ⟨(1+N)*R,by positivity,?_⟩
  intro γ c C a A L f hγ hf hk hB hi m hm x hx r hr
  have h₀ := zero_lt_one.trans_le hm
  have hD := Center.diss_nonneg b γ hf.density
  have ht := absorb hb.exponent.1 hu hr hD (mul_pos hQ (pow_pos h₀ 11)) hN
    (fisherAt_pos hf.density) (fisherAt_int hf) ((fisherAt_integral hf).trans_le hi)
    (fun _ => hj hf hr) (fun H hH => h hγ hf hk hB hi m hm x hx H hH r hr)
  have he : Growth (FisherAt f) x r ν₀ (R*m^22*(1+Center.diss b γ f)) := by
    intro s hs
    have := hr.trans_le hs
    exact (ht s hs).trans (mul_le_mul_of_nonneg_right (scale_cost hQ hm hN hD K)
      (by positivity))
  constructor
  · refine (he _ le_rfl).trans ?_
    rw [mul_assoc (1+N) R, mul_assoc (1+N)]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity)
      (le_add_of_nonneg_right hN.le)) (by positivity)
  refine (hj hf hr he _ le_rfl).trans ?_
  simp only [mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

end Nested
end Fisher.LocalCap
end FengWangKac.Boltzmann
