import FengWangKac.BoltzmannWeightedCapPowers
import FengWangKac.BoltzmannHSEaaRiesz

/-! # A bound for the mass terms at every starting radius -/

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

theorem stack_total (hν : 0 < ν₀) (hu : ν₀ < 1) :
    ∃ N > (0:ℝ), ∀ ⦃c C a A L : ℝ⦄ ⦃f : Velocity → ℝ⦄ ⦃x : Velocity⦄
      ⦃R r : ℝ⦄, LogSlice f c C a A L → 0 < r →
      (∀ n, total (FisherAt f) x ν₀ (scale r n) ≤ R) →
      ∀ s > (0:ℝ), ∀ n, powerSum f x (2+ν₀) s n ≤ N*R := by
  obtain ⟨N,hN,h⟩ := stack hν hu
  refine ⟨N,hN,?_⟩
  intro c C a A L f x R r hf hr hi s hs n
  have hz : Tendsto (scale r) atTop (𝓝 0) := by
    simpa only [scale,mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)).const_mul r
  obtain ⟨j,hj⟩ := (hz.eventually (ge_mem_nhds hs)).exists
  refine (h hf x (scale_pos hr j) hj n).trans (mul_le_mul_of_nonneg_left ?_ hN.le)
  rw [show scale (scale r j) n = scale r (j+n) by unfold scale; rw [pow_add,mul_assoc]]
  exact hi _

theorem mass_stacks (hb : PowerAngles b β ν₀ (π/2) l D) (hu : ν₀ < 1) (K B : ℝ) :
    ∃ M > (0:ℝ), ∀ ⦃γ c C a A L : ℝ⦄ ⦃f : Velocity → ℝ⦄, VerySoft γ →
      LogSlice f c C a A L → Expected volume (Relaxation.weight 2 f) K →
      Expected volume (fun v => f v^3) B → information f ≤ K → ∀ x,
      ∀ s > (0:ℝ), ∀ n, powerSum f x (2+ν₀) s n ≤
        M*bracket x^22*(1+Center.diss b γ f) := by
  obtain ⟨N,hN,hj⟩ := stack_total hb.exponent.1 hu
  obtain ⟨R,hR,h⟩ := regularized hb hu K B
  refine ⟨N*R,by positivity,?_⟩
  intro γ c C a A L f hγ hf hk hB hi x s hs n
  obtain ⟨r,hr,hh⟩ := h hγ hf hk hB hi _ (bracket_ge_one x) _ (norm_le_bracket x)
  exact (hj hf hr (fun i => (hh i).1) _ hs n).trans_eq (by ring)

end Polynomial
end Nested.Endpoint
end Fisher.LocalCap
end FengWangKac.Boltzmann
