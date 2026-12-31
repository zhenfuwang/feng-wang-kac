import FengWangKac.BoltzmannHSEaaAbsorb

/-! # A bound independent of the regularization radius -/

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


namespace Nested.Endpoint
variable {H J G P Q V W' I k ι : ℝ}

variable {n i j : ℕ} {θ α : ℝ}

/-- The angular windows have bounded total cost. A fixed, sufficiently large
comparison radius absorbs both stacks of mass terms through the Hardy test. -/
theorem regularized (hb : PowerAngles b β ν₀ (π/2) l D) (hu : ν₀ < 1) (K B : ℝ) :
    ∃ R > (0:ℝ), ∀ ⦃γ c C a A L : ℝ⦄ ⦃f : Velocity → ℝ⦄, VerySoft γ →
      LogSlice f c C a A L → Expected volume (Relaxation.weight 2 f) K →
      Expected volume (fun v => f v^3) B → information f ≤ K →
      ∀ m ≥ (1:ℝ), ∀ x, ‖x‖ ≤ m → ∃ s > (0:ℝ), ∀ n,
        total (FisherAt f) x ν₀ (scale s n) ≤ R*m^22*(1+Center.diss b γ f) ∧
        total f x (2+ν₀) (scale s n) ≤ R*m^22*(1+Center.diss b γ f) := by
  obtain ⟨Q,hQ,E,hE,h⟩ := estimate hb hu K B
  obtain ⟨N,hN,hj⟩ := stack hb.exponent.1 hu
  obtain ⟨P,hP,hp⟩ := geometric (sub_pos.mpr hu)
  let R := 2*(1+4*2^ν₀*Q*N)*(4*|K|+2^ν₀*Q*(P+1))
  let k := (Clipped.slack ((2+ν₀)/2))⁻¹^2
  have hR : 0 < R := by unfold R; positivity
  have hk : 0 ≤ k := by unfold k; positivity
  refine ⟨(1+k)*R,by positivity,?_⟩
  intro γ c C a A L f hγ hf h₁ h₂ hi m hm x hx
  let H := (1+4*2^ν₀*Q*N)*m^11
  have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (by positivity)) (one_le_pow₀ hm)
  have hH' := zero_lt_one.trans_le hH
  let s := 1/(4*H)
  have hs : 0 < s := by unfold s; positivity
  have hδ : H*s = 1/4 := by unfold s; field_simp
  have hs₁ : s ≤ 1 := (le_mul_of_one_le_left hs.le hH).trans (by linarith)
  have hm' := zero_lt_one.trans_le hm
  have hE' := zero_lt_one.trans_le hE
  have hD := Center.diss_nonneg b γ hf.density
  have hG : s ≤ (1+E*m)*(H*s) := (le_mul_of_one_le_left hs.le hH).trans
    (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity)))
  refine ⟨s,hs,fun n => ?_⟩
  have ht := prices hf hb.folded hγ hs hH (mul_pos hQ (pow_pos hm' 11)) n
    (hp s ⟨hs,hs₁⟩ n) (hj hf x hs le_rfl n) (hj hf x hs hG n)
    (fun i => h hγ hf h₁ h₂ hi m hm x hx H hH _ (scale_pos hs i)
      ((mul_le_mul_of_nonneg_left ((scale_antitone hs (Nat.zero_le i)).trans_eq
        (scale_zero _)) hH'.le).trans_eq hδ))
  have he := sum_bound hf hi hb.exponent.1 hu hP hD hm hN hQ rfl rfl ht
  rw [mul_assoc (1+k) R,mul_assoc (1+k)]
  constructor
  · exact he.trans (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right hk))
  exact (hardy hf (scale_pos hs n) hb.exponent.1 hu x).trans
    (mul_le_mul (le_add_of_nonneg_left zero_le_one) he
      (total_nonneg (fisherAt_pos hf.density) _ _ (scale_pos hs n)) (by positivity))

end Nested.Endpoint
end Fisher.LocalCap
end FengWangKac.Boltzmann
