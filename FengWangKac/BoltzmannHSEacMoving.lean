import FengWangKac.BoltzmannHSEacBudget

/-! # Summable local Fisher and mass envelopes with moving centers -/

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

theorem algebra (hQ : 0 < Q) (hN : 0 < N) (hK : 0 ≤ K) (P : ℝ) :
    Q*((1+4*Q*N)*P+(N*K+N*K)/(1+4*Q*N)) ≤ Q*(1+4*Q*N)*P+K/2 := by
  rw [mul_add,← mul_assoc]
  apply add_le_add le_rfl
  field_simp
  linarith only [hK]

/-- Use of the dyadic estimate is stable under an arbitrary change of center
at each radius. In particular the sum controls the largest local mass at each
scale, including when different packets realize these largest masses. -/
theorem moving (hb : PowerAngles b β ν₀ (π/2) l D) (hu : ν₀ < 1)
    (K B : ℝ) (hm : 1 ≤ m) :
    ∃ R > (0:ℝ), ∀ ⦃γ c C a A L : ℝ⦄ ⦃f : Velocity → ℝ⦄, VerySoft γ →
      LogSlice f c C a A L → Expected volume (Relaxation.weight 2 f) K →
      Expected volume (fun v => f v^3) B → information f ≤ K → ∀ n,
      Stack (series (FisherAt f) ν₀) m n (R*(1+Center.diss b γ f)) ∧
      Stack (series f (2+ν₀)) m n (R*(1+Center.diss b γ f)) := by
  obtain ⟨Q,hQ,G,hG,h⟩ := normalized hb hu K B hm
  obtain ⟨N,hN,hn⟩ := mass_stack hb.exponent.1 hu
  have hp := zero_lt_one.trans_le hQ
  have hm' := zero_lt_one.trans_le hm
  let H := 1+4*Q*N
  have hH : 1 ≤ H := le_add_of_nonneg_right (by positivity)
  have hH' := zero_lt_one.trans_le hH
  obtain ⟨P,hP,hb'⟩ := score_sum hb.folded hb.exponent.1 hu hH' K
  obtain ⟨J,_,hj⟩ := Nested.sharp hb hu K B
  let R := 2*(Q*H*P)
  have hR : 0 < R := by unfold R; positivity
  refine ⟨(1+N)*R,by positivity,?_⟩
  intro γ c C a A L f hγ hf h₁ h₂ hi n
  have hz := hj hγ hf h₁ h₂ hi m hm
  have hr : Radii (FisherAt f) m ν₀ (J*m^22*(1+Center.diss b γ f)) :=
    fun x hx r hs => (hz x hx r hs).1
  let U := 1+Center.diss b γ f
  have hU : 0 ≤ U := add_nonneg zero_le_one (Center.diss_nonneg _ _ hf.density)
  have ht : Stack (series (FisherAt f) ν₀) m n (R*U) := by
    unfold R
    rw [mul_assoc 2,mul_assoc (Q*H)]
    refine Stack.absorb hm'.le ⟨_,series_bound hr n⟩ ?_
      (series_pos (fisherAt_pos hf.density) _)
    intro T hT hs s h₀ ξ hξ
    have h₃ := hn hm'.le hf hr hs
    have h₄ := stack_step hb.folded hH' hG hp h₃ (fun r hr => hb' hγ hf r hr n)
      (fun x hx => h hγ hf h₁ h₂ hi x hx H hH)
    exact (h₄ s h₀ ξ hξ).trans (algebra hp hN hT (P*U))
  rw [mul_assoc]
  exact ⟨fun s hs ξ hξ => (ht s hs ξ hξ).trans
    (le_mul_of_one_le_left (mul_nonneg hR.le hU) (le_add_of_nonneg_right hN.le)),
    fun s hs ξ hξ => (hn hm'.le hf hr ht s hs ξ hξ).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (mul_nonneg hR.le hU))⟩

end Nested.Endpoint
end Fisher.LocalCap
end FengWangKac.Boltzmann
