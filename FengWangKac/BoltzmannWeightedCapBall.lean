import FengWangKac.BoltzmannWeightedCapShell
import FengWangKac.BoltzmannHSEaaBall

/-! # A scaled ball estimate with polynomially decaying dissipation -/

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
namespace Polynomial
open PowerWeight.Retained
variable (j₀ : ℕ)

theorem estimate (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1)
    (K B : ℝ) :
    ∃ C₀ > (0:ℝ), ∃ E ≥ (1:ℝ), ∀ ⦃γ c C a A L : ℝ⦄ ⦃f : Velocity → ℝ⦄, VerySoft γ →
      LogSlice f c C a A L → Expected volume (Relaxation.weight 2 f) K →
      Expected volume (fun v => f v^3) B → information f ≤ K →
      ∀ m ≥ (1:ℝ), ∀ x, ‖x‖ ≤ m → ∀ H, ∀ hH : (1:ℝ) ≤ H, ∀ s, ∀ hs : 0 < s, H*s ≤ 1/4 → (1+E*m)*(H*s) ≤ 1 →
      powerAt (FisherAt f) x ν₀ s ≤ C₀*m^11 *
        (H*(s^(1-ν₀)+discount j₀ x * PowerWeight.Retained.diss j₀ (windowLaw hb.folded
          (mul_pos (zero_lt_one.trans_le hH) hs)) γ f)+
          (powerAt f x (2+ν₀) s + powerAt f x (2+ν₀) ((1+E*m)*(H*s)))/H) := by
  obtain ⟨M,hM,h⟩ := angular j₀ hb
  obtain ⟨T,r,E,hp⟩ := parameters 1 K B
  have hr := hp.aperture.1
  have hE := hp.radius
  have hE' : 1 ≤ E := by linarith [hp.high,hp.truncation]
  have hP := first_nonneg K B E
  have hQ := mass_nonneg hE r
  refine ⟨4*M*(E^3+firstCost K B E+massCost E r)/r^2,by positivity,E,hE',?_⟩
  intro γ c C a A L f hγ hf hk hB hi m hm x hx H hH s hs hδ hR
  have hh := zero_lt_one.trans_le hH
  have hp₁ := zero_lt_one.trans_le hm
  have hu := le_mul_of_one_le_left hs.le hH
  have hs' := hu.trans (hδ.trans (by norm_num : (1:ℝ)/4 ≤ 1))
  have hl := (Two.dilate hp hm).pair hf hk hB hx hs'
  have hδ' : H*s ∈ Ioc (0:ℝ) (1/4) := ⟨mul_pos hh hs,hδ⟩
  have ht := (h _ hδ').integrated hM.le hf (windowLaw_folded _ _) hγ (show 0 < r/m^2 by positivity)
    (inv_pos.mpr hh) hu ⟨mul_pos hh hs,hδ⟩ x (show 0 < E*m by positivity) hR
  let r' := (1+E*m)*(H*s)
  have hr' : 0 < r' := by unfold r'; positivity
  let J := powerAt f x (2+ν₀) s + powerAt f x (2+ν₀) r'
  have h₁ := at_pos hf.density x (2+ν₀) hs
  have h₂ := at_pos hf.density x (2+ν₀) hr'
  have hJ : 0 ≤ J := add_nonneg h₁ h₂
  have h₃ := scaled_remainder (J := J) hf hB hi hν hs hδ hE hr hm hH
    (amount hs (le_add_of_nonneg_right h₂)) (amount hr' (le_add_of_nonneg_left h₁)) hJ
  let b' := windowLaw hb.folded hδ'.1
  have he := (add_le_add le_rfl h₃).trans
    (collect hν hγ hs hE' hP hQ hH hm (mul_nonneg (discount_pos j₀ x).le
      (PowerWeight.Retained.diss_nonneg j₀ b' γ hf.density)) hJ)
  have ht' := (hl.trans ht).trans (mul_le_mul_of_nonneg_left he hM.le)
  rw [powerAt,Real.rpow_neg hs.le,inv_mul_le_iff₀ (by positivity),
    ← mul_le_mul_iff_right₀ (show 0 < (r/m^2)^2/4 by positivity)]
  refine ht'.trans_eq ?_
  unfold J r' b'
  field_simp

end Polynomial
end Nested.Endpoint
end Fisher.LocalCap
end FengWangKac.Boltzmann
