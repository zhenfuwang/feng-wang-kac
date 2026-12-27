import FengWangKac.BoltzmannProductStatistic
import FengWangKac.BoltzmannAdditive

/-! # Additive entropy control of the absolute pair average -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}

open Sums
variable {H : Pair → ℝ}

def additiveConstant (a A : ℝ) := (1+2*exp (1/2)) / additiveScale a A

theorem additiveConstant_pos (ha : 0 < a) (hA : 0 ≤ A) : 0 < additiveConstant a A :=
  div_pos (by positivity) (additiveScale_pos ha hA)

theorem additive_stat (hn : 2 ≤ n) (hf : PositiveDensity f)
    (hF : EntropyPair F (tensorDensity f))
    (hg : ExpWeight (hf.law : Measure Velocity) U a A)
    (hc : Centered (hf.law : Measure Velocity) H) (hC : 0 < C)
    (he : ∀ v w, |H (v,w)| ≤ C*(U v+U w)) :
    Expected (ParticleFisher.law F) (fun V => |pairAverage H V|)
      (C * (additiveConstant a A * (1+∫ V, entropyDensity F (tensorDensity f) V))) := by
  haveI := particle_law_probability hF.integrable_left hF.nonneg hF.mass
  obtain ⟨hk,ht⟩ := particle_kl hF
  rw [hf.tensor_law] at hk ht
  have hb (v w : Velocity) : |C⁻¹*H (v,w)| ≤ U v+U w := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr hC),inv_mul_le_iff₀ hC]
    exact he v w
  have hu := scaled_center hc C⁻¹
  obtain ⟨hs,hi,hl⟩ := additive hu hn hg hb
  have hm := stat_abs_meas hu.measurable n n
  have hh := (measure_gibbs hk hs hm (fun _ => abs_nonneg _) ⟨hi,hl⟩).scale hC.le
  have hp := ENNReal.toReal_nonneg.trans_eq ht
  unfold Sharp.Rosenthal.law at hh
  simp_rw [scaled_stat hC,ht] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  rw [additiveConstant,div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hs.le
  nlinarith only [mul_nonneg (exp_pos (1/2)).le hp]

theorem additive_average_le (hn : 2 ≤ n) (hf : PositiveDensity f)
    (hF : EntropyPair F (tensorDensity f))
    (hg : ExpWeight (hf.law : Measure Velocity) U a A)
    (hc : Centered (hf.law : Measure Velocity) H) (hC : 0 < C)
    (he : ∀ v w, |H (v,w)| ≤ C*(U v+U w)) :
    (∫ V, F V * pairAverage H V) ≤
      C * (additiveConstant a A * (1+∫ V, entropyDensity F (tensorDensity f) V)) := by
  have hh := additive_stat hn hf hF hg hc hC he
  have hi : (∫ V, F V * pairAverage H V) = ∫ V, pairAverage H V ∂ParticleFisher.law F := by
    rw [ParticleFisher.integral_law hF.integrable_left hF.nonneg]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
  rw [hi]
  exact (le_abs_self _).trans (abs_integral_le_integral_abs.trans hh.le)

end FengWangKac.Boltzmann
