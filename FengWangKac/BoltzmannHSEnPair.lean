import FengWangKac.BoltzmannHSEnCollect

/-! # A conditional estimate for balls centered at arbitrary velocities -/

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

theorem estimate (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1)
    (K B : ℝ) :
    ∃ C₀ > (0:ℝ), ∀ ⦃γ c C a A L : ℝ⦄ ⦃f : Velocity → ℝ⦄, VerySoft γ →
      LogSlice f c C a A L → Expected volume (Relaxation.weight 2 f) K →
      Expected volume (fun v => f v^3) B → information f ≤ K →
      ∀ m ≥ (1:ℝ), ∀ x, ‖x‖ ≤ m → ∀ H ≥ (1:ℝ), ∀ r₀ > (0:ℝ),
      ∀ J ≥ (0:ℝ), Growth f x r₀ (2+ν₀) J →
        ∀ s ≥ r₀, H*s ≤ 1/4 →
          (∫ v in closedBall x s, FisherAt f v) ≤
            C₀*m^11*(H*(1+Center.diss b γ f)+J/H)*s^ν₀ := by
  obtain ⟨M,hM,h⟩ := angular hb
  obtain ⟨T,r,E,hp⟩ := parameters 1 K B
  have hr := hp.aperture.1
  have hE := hp.radius
  have hE' : 1 ≤ E := by linarith [hp.high,hp.truncation]
  have hP := first_nonneg K B E
  have hQ := mass_nonneg hE r
  refine ⟨4*M*(E^3+firstCost K B E+massCost E r)/r^2,by positivity,?_⟩
  intro γ c C a A L f hγ hf hk hB hi m hm x hx H hH r₀ hr₀ J hJ hg s h₀ hδ
  have hs := hr₀.trans_le h₀
  have hh := zero_lt_one.trans_le hH
  have h₁ := zero_lt_one.trans_le hm
  have hu := le_mul_of_one_le_left hs.le hH
  have hs' := hu.trans (hδ.trans (by norm_num : (1:ℝ)/4 ≤ 1))
  have hl := (Two.dilate hp hm).pair hf hk hB hx hs'
  have ht := h.integrated hM.le hf hb.folded hγ (show 0 < r/m^2 by positivity)
    (inv_pos.mpr hh) hu ⟨mul_pos hh hs,hδ⟩ x (show 0 < E*m by positivity)
  have he := (add_le_add le_rfl (scaled_remainder hf hB hi hν hs h₀ hδ hE hr hm hH hg hJ)).trans
    (collect hν hγ hs hs' hE' hP hQ hH hm (Center.diss_nonneg b γ hf.density) hJ)
  rw [← mul_le_mul_iff_right₀ (show 0 < (r/m^2)^2/4 by positivity)]
  refine (hl.trans ht).trans ((mul_le_mul_of_nonneg_left he hM.le).trans_eq ?_)
  field_simp

end Nested
end Fisher.LocalCap
end FengWangKac.Boltzmann
