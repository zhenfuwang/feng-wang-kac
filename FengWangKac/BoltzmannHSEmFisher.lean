import FengWangKac.BoltzmannHSEmRemainder

/-! # A spatial Fisher modulus with polynomial dependence on the velocity -/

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


/-- Two-radius comparison at a ball centered at any velocity. The polynomial
loss comes from the partner aperture and the speed restriction alone. -/
theorem two_local_fisher (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ (π/2) l D)
    (K B : ℝ) :
    ∃ C₀ > (0:ℝ), ∀ ⦃c C a A L : ℝ⦄ ⦃f : Velocity → ℝ⦄,
      LogSlice f c C a A L → Expected volume (Relaxation.weight 2 f) K →
      Expected volume (fun v => f v^3) B → information f ≤ K →
      ∀ m ≥ (1:ℝ), ∀ v₀, ‖v₀‖ ≤ m → ∀ δ ∈ Ioc (0:ℝ) (1/4),
        (∫ v in closedBall v₀ (δ^2), f v * ‖logGradient f v‖^2) ≤
          C₀*m^8*(δ^ν₀ * Center.diss b γ f + δ) := by
  obtain ⟨M,hM,h⟩ := two_angular hb
  obtain ⟨T,r,E,hp⟩ := parameters 1 K B
  have hr := hp.aperture.1
  have hE := hp.radius
  have hE' : 1 ≤ E := by linarith [hp.high,hp.truncation]
  have hJ := Two.error_nonneg K B E r
  let J := Two.error K B E r
  refine ⟨4*M*(E^3+J)/r^2,by unfold J; positivity,?_⟩
  intro c C a A L f hf hk hB hi m hm v₀ hv δ hδ
  have hj : 0 ≤ J := hJ
  have h₀ := zero_lt_one.trans_le hm
  have hd := hδ.1
  have h₁ := (Two.dilate hp hm).pair hf hk hB hv
    (pow_le_one₀ hδ.1.le (hδ.2.trans (by norm_num)) (n := 2))
  have h₂ := h.integrated hM.le hf hb.folded hγ (show 0 < r/m^2 by positivity)
    hδ v₀ (show 0 < E*m by positivity)
  have hD := Center.diss_nonneg b γ hf.density
  have h₃ : δ^ν₀ * ((E*m)^γ)⁻¹ * Center.diss b γ f +
      (∫ p, Two.remainder f v₀ δ (r/m^2) (E*m) p) ≤
      (E^3+J)*m^4*(δ^ν₀ * Center.diss b γ f + δ) := by
    refine (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Two.factor_bound hγ hE' hm) (by positivity : 0 ≤ δ^ν₀)) hD)
      (Two.scaled_remainder hf hB hi hδ hE hr hm v₀)).trans ?_
    change _ + J * _ ≤ _
    linarith only [show 0 ≤ E^3*m^4*δ by positivity,
      show 0 ≤ J*m^4*(δ^ν₀*Center.diss b γ f) by positivity]
  rw [← mul_le_mul_iff_right₀ (show 0 < (r/m^2)^2/4 by positivity)]
  refine (h₁.trans h₂).trans ((mul_le_mul_of_nonneg_left h₃ hM.le).trans_eq ?_)
  field_simp

end Fisher.LocalCap
end FengWangKac.Boltzmann
