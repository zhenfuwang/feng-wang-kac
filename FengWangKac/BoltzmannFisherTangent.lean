import FengWangKac.BoltzmannFisherConsistency

/-! # A one-sided comparison of Fisher information with the velocity equation residual -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Fisher
namespace Approximation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}

theorem residual_test (hf : LogSlice f c C a A L) (hg : LogSlice g c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ) (ht : QuadraticTest ψ K) (r : ℝ) :
    r * ((∫ v, ψ v*f v)-(∫ v, ψ v*g v)) - (∫ v, ψ v * softQ b γ f v) ≤
      K * defect b γ f g r := by
  have hi := (energy_bell (half_pos (half_pos hf.bounds.decay)) (fluxConstant L C a b))
  have hs : Integrable (fun v => ψ v * softQ b γ f v) := by
    refine (hi.const_mul K).mono' (ht.measurable.mul
      (source_measurable hf b γ)).aestronglyMeasurable ?_
    exact ae_of_all _ fun v => ht.majorant (soft_majorant hf hb hγ v)
  have ha := ht.integrable hf
  have hd := ht.integrable hg
  rw [← integral_sub ha hd,← integral_const_mul,← integral_sub ((ha.sub' hd).const_mul r) hs,
    defect,← integral_const_mul]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((error_int hf hg hb hγ r).const_mul K)
    (ae_of_all _ fun v => ?_)
  rw [← mul_sub,mul_left_comm r,← mul_sub,norm_mul,Real.norm_eq_abs (r*_ - _),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (ht.bound v) (abs_nonneg _)

theorem tangent (hf : LogSlice f c C a A L) (hg : LogSlice g c C a A L)
    (h₁ : ContDiff ℝ 2 f) (h₂ : ContDiff ℝ 2 g)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hs : SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) (hr : 0 ≤ r) :
    r * (information f - information g) ≤ (L^2+6*L) * defect b γ f g r := by
  have h := to_datum hf h₁
  have ht := residual_test hf hg hb.folded hγ (potential_test h) r
  rw [contact h] at ht
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (support h (to_datum hg h₂)) _) hr).trans
    ((le_sub_iff_add_le.mpr (add_le_of_nonpos_right (production h hb hγ hs hd))).trans ht)

end Approximation
end Fisher

end FengWangKac.Boltzmann
