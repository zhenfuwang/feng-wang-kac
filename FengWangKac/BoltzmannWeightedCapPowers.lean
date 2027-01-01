import FengWangKac.BoltzmannWeightedCapRadii

/-! # Balancing the dilation, the remainder and the velocity discount -/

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

theorem account (hm : 1 ≤ m) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hM : 0 ≤ M)
    (hD : 0 ≤ D) (hB : B ≤ 16*D)
    (hz : m^(2*(j₀+22))*V ≤ 1) (hH : H = m^(j₀+33))
    (hρ : ρ = (2/m)^(2*(j₀+22)))
    (hJ : J = M*m^22*(1+B))
    (hi : I ≤ Q*m^11*(H*(P*V+ρ*D)+(J+J)/H)) :
    m^j₀*I ≤ Q*(P+2^(2*(j₀+22))+32*M)*(1+D) := by
  have hp := zero_lt_one.trans_le hm
  have hh : 0 < H := hH.symm ▸ pow_pos hp (j₀+33)
  have h₁ : m^j₀*m^11*H = m^(2*(j₀+22)) := by
    rw [hH,← pow_add,← pow_add]
    congr 1
    omega
  have h₂ : m^j₀*m^11*m^22 = H := by
    rw [hH,← pow_add,← pow_add]
  have h₃ : m^(2*(j₀+22))*ρ = 2^(2*(j₀+22)) := by
    rw [hρ,← mul_pow,mul_div_cancel₀ _ hp.ne']
  have he : m^j₀*(Q*m^11*(H*(P*V+ρ*D)+(J+J)/H)) =
      Q*(P*(m^(2*(j₀+22))*V)+2^(2*(j₀+22))*D+2*M*(1+B)) := by
    calc
      _ = Q*(P*(m^j₀*m^11*H*V)+(m^j₀*m^11*H)*ρ*D+
          2*M*(1+B)*(m^j₀*m^11*m^22)/H) := by rw [hJ]; ring
      _ = _ := by rw [h₁,h₃,h₂,mul_div_cancel_right₀ _ hh.ne']
  refine (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ m^j₀)).trans (he.trans_le ?_)
  rw [mul_assoc Q]
  apply mul_le_mul_of_nonneg_left _ hQ
  linarith only [mul_le_mul_of_nonneg_left hz hP,mul_nonneg hP hD,
    mul_le_mul_of_nonneg_left hB hM,hM,show 0 ≤ (2:ℝ)^(2*(j₀+22)) by positivity]

end Polynomial
end Nested.Endpoint
end Fisher.LocalCap
end FengWangKac.Boltzmann
