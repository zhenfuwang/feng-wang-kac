import FengWangKac.BoltzmannWeightedCapBall
import FengWangKac.BoltzmannWeightedCapMass
import FengWangKac.BoltzmannWeightedDissCenter

/-! # Decay of critical Fisher stacks at arbitrarily high polynomial order -/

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

/-- Arbitrary polynomial decay of the full sum of critical local Fisher
masses. The initial radius depends only polynomially on the center. -/
theorem fisher_stacks (hb : PowerAngles b β ν₀ (π/2) l D) (hu : ν₀ < 1) (K B : ℝ) :
    ∃ L₀ : ℕ, ∃ A₀ ≥ (1:ℝ), ∃ R > (0:ℝ), ∀ ⦃γ c C a A L : ℝ⦄ ⦃f : Velocity → ℝ⦄, VerySoft γ →
      LogSlice f c C a A L → Expected volume (Relaxation.weight 2 f) K →
      Expected volume (fun v => f v^3) B → information f ≤ K → ∀ x, ∀ n,
        bracket x^j₀ * powerSum (FisherAt f) x ν₀ (A₀*bracket x^L₀)⁻¹ n ≤
          R*(1+PowerWeight.Retained.diss (j₀+21) b γ f) := by
  obtain ⟨Q,hQ,E,hE,h⟩ := estimate (j₀+21) hb hu K B
  obtain ⟨M,hM,hm⟩ := mass_stacks hb hu K B
  obtain ⟨P,hP,hp⟩ := geometric_small (sub_pos.mpr hu)
  obtain ⟨L₀,A₀,hA,hR⟩ := radii j₀ hE hu
  refine ⟨L₀,A₀,hA,Q*(P+2^(2*(j₀+22))+32*M),by positivity,?_⟩
  intro γ c C a A L f hγ hf hk hB hi x n
  let m := bracket x
  let H := m^(j₀+33)
  let s := (A₀*m^L₀)⁻¹
  have h₁ : 1 ≤ m := bracket_ge_one x
  have h₂ := zero_lt_one.trans_le h₁
  have h₃ := zero_lt_one.trans_le hE
  have hH : 1 ≤ H := one_le_pow₀ h₁
  have hh := zero_lt_one.trans_le hH
  obtain ⟨hs,_,hδ,hG,hV⟩ := hR m h₁
  change 0 < s at hs
  change H*s ≤ 1/4 at hδ
  change (1+E*m)*(H*s) ≤ 1 at hG
  have ha := hm hγ hf hk hB hi x
  have hx : 0 < 1+E*m := by positivity
  have ht := prices (j₀+21) hf hb.folded hγ hs hH (mul_pos hQ (pow_pos h₂ 11)) n
    (hp _ hs n) (ha _ hs n) (ha _ (mul_pos hx (mul_pos hh hs)) n)
    (fun i => by
      have he := mul_le_mul_of_nonneg_left ((scale_antitone hs (Nat.zero_le i)).trans_eq
        (scale_zero _)) hh.le
      exact h hγ hf hk hB hi m h₁ x (norm_le_bracket x) H hH _ (scale_pos hs i)
        (he.trans hδ) ((mul_le_mul_of_nonneg_left he hx.le).trans hG))
  exact account j₀ h₁ hP.le hQ.le hM.le (PowerWeight.Retained.diss_nonneg _ _ _ hf.density)
    (center_bound _ hf hb.folded hγ) hV rfl rfl rfl ht

end Polynomial
end Nested.Endpoint
end Fisher.LocalCap
end FengWangKac.Boltzmann
