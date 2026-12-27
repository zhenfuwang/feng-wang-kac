import FengWangKac.BoltzmannDensityKL
import FengWangKac.BoltzmannGeneratorBound

/-! # The absolute centered statistic under a particle density -/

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
open Sums
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}

variable {g' : Velocity → ℝ} {H : Pair → ℝ}

theorem scaled_stat (hC : 0 < C) (H : Pair → ℝ) (V : Configuration n) :
    C * |stat n (fun p => C⁻¹ * H p) V| = |pairAverage H V| := by
  rw [← abs_of_pos hC,← abs_mul,abs_of_pos hC]
  congr 1
  unfold stat Sums.pairSum pairAverage extract
  rw [← pairs_mul,mul_left_comm C, mul_inv_cancel_left₀ hC.ne']

theorem scaled_center (hc : Centered μ H) (a : ℝ) :
    Centered μ (fun p => a * H p) := by
  refine ⟨measurable_const.mul hc.measurable,fun x y => congrArg (a * ·) (hc.symmetry x y),?_⟩
  filter_upwards [hc.row] with x hx
  rw [integral_const_mul,hx,mul_zero]

theorem product_stat (hn : 2 ≤ n) (hf : PositiveDensity f)
    (hF : EntropyPair F (tensorDensity f))
    (hg : PowerWeight (hf.law : Measure Velocity) g' r A)
    (hj : Joint (ParticleFisher.law F) g' r A)
    (hc : Centered (hf.law : Measure Velocity) H) (hC : 0 < C)
    (he : ∀ v w, |H (v,w)| ≤ C*g' v*g' w) :
    Expected (ParticleFisher.law F) (fun V => |pairAverage H V|)
      (C * (productConstant r A * (1+∫ V, entropyDensity F (tensorDensity f) V))) := by
  haveI := particle_law_probability hF.integrable_left hF.nonneg hF.mass
  obtain ⟨hk,ht⟩ := particle_kl hF
  rw [hf.tensor_law] at hk ht
  have hb : ProductBound (fun p => C⁻¹*H p) g' := by
    intro v w
    rw [abs_mul,abs_of_pos (inv_pos.mpr hC),inv_mul_le_iff₀ hC,← mul_assoc]
    exact he v w
  have hh := (multiplicative hn (scaled_center hc C⁻¹) hb hg hj hk).scale hC.le
  unfold Sharp.Rosenthal.law at hh
  simp_rw [scaled_stat hC,ht] at hh
  exact hh

theorem product_average_le (hn : 2 ≤ n) (hf : PositiveDensity f)
    (hF : EntropyPair F (tensorDensity f))
    (hg : PowerWeight (hf.law : Measure Velocity) g' r A)
    (hj : Joint (ParticleFisher.law F) g' r A)
    (hc : Centered (hf.law : Measure Velocity) H) (hC : 0 < C)
    (he : ∀ v w, |H (v,w)| ≤ C*g' v*g' w) :
    (∫ V, F V * pairAverage H V) ≤
      C * (productConstant r A * (1+∫ V, entropyDensity F (tensorDensity f) V)) := by
  have hh := product_stat hn hf hF hg hj hc hC he
  have hi : (∫ V, F V * pairAverage H V) = ∫ V, pairAverage H V ∂ParticleFisher.law F := by
    rw [ParticleFisher.integral_law hF.integrable_left hF.nonneg]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
  rw [hi]
  exact (le_abs_self _).trans (abs_integral_le_integral_abs.trans hh.le)

end FengWangKac.Boltzmann
