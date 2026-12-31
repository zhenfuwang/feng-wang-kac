import FengWangKac.BoltzmannHSLlContact

/-! # Uniform damping at high maxima in an L¹ neighbourhood -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Damping
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ}


theorem Split.height (h : Split γ₀ γ₁ n α) (hb : PowerAngles b β ν₀ (π/2) l D)
    (K B P U Y : ℝ) :
    ∃ M > 0, U < M ∧ ∃ δ > 0,
      ∀ ⦃γ c C a A L : ℝ⦄ ⦃f g : Velocity → ℝ⦄ ⦃v : Velocity⦄, VerySoft γ → γ₀ ≤ γ →
        LogSlice f c C a A L → Expected volume (Relaxation.weight n f) P →
        Expected volume (Relaxation.weight 2 f) K → Expected volume (fun y => f y^3) B →
        Integrable g → (∀ y, 0 ≤ g y) → (∀ y, g y ≤ Y) → velocityL1 f g ≤ δ →
        f v = M → (∀ y, f y ≤ M) → softQ b γ f v < 0 := by
  obtain ⟨R,X,hc⟩ := cuts K B
  have hd := mul_pos (bandCost_pos hb.lower_pos hc.angular ν₀) (damping_pos hc.radius)
  have ht := ((tendsto_rpow_atTop hb.exponent.1).const_mul_atTop hd).eventually
    (eventually_gt_atTop (4 * allowance γ₁ P Y * b.betaTwo))
  obtain ⟨M,hM,hu,hm,ht⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((eventually_gt_atTop U).and ((eventually_gt_atTop (4*X/π)).and ht))).exists
  obtain ⟨δ,hδ,hnear⟩ := h.near hM P Y
  refine ⟨M,hM,hu,δ,hδ,?_⟩
  intro γ c C a A L f g v hγ he hf hp hk hB hg hnn hy hl hv hh
  have hlo := hnear hγ he hf.density hf.continuous hp hg hnn hy hh hl v
  have hx : 2*(X/f v) ≤ π/2 := by
    rw [hv,← mul_div_assoc,div_le_iff₀ hM]
    linarith only [(div_lt_iff₀ pi_pos).mp hm]
  have hq := collision hc hγ hb hf (fun w => (hh w).trans_eq hv.symm) hk hB hx
  rw [hv] at hq
  have hl' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlo hM.le) b.second_pos.le
  have hn := mul_lt_mul_of_pos_left ht (div_pos hM (Real.rpow_pos_of_pos (bracket_pos v) (-γ)))
  simp only [div_eq_mul_inv] at hq hl' hn
  linarith only [hq,hl',hn]

end Continuation.Damping
end FengWangKac.Boltzmann
