import FengWangKac.BoltzmannHSLuApprox

/-! # Empirical deviations under approximation on compact sets -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.PairLimit
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory LongTime Appendix
open Sharp.Sobolev

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {q : ℝ → Velocity → ℝ} {γ' : ℝ}
variable {G J H : Velocity → Velocity} {Gs : ℕ → Velocity → Velocity}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {μ' : Measure Ω'}
variable {V W : Ω → Velocity} {Vs Ws : ℕ → Ω → Velocity}
variable {𝒰 : Ultrafilter ℕ}

variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}


open Appendix.Regularized Viscosity
open Partial.Smoothing
variable {P : Scheme b γ f} {Z : ∀ n, ℝ → State n}
variable {J₁ J₂ : Pair → ℝ} {X₁ X₂ : Configuration n → ℝ} {i₁ i₂ : Fin n}

variable {W₀ W' : Rate} {F F' : Event → ℝ} {X₀ : Spin}
variable {V₀ : Event} {M₀ : ℝ≥0∞}


namespace Action

theorem value_error {q : Velocity → ℝ} (hf : Density f) (hψ : Continuous ψ) (hb : ∀ v, |ψ v| ≤ 1)
    (hc : Probe g) (hd : Probe q)
    (ha : ∀ v, |ψ v - 2 * g v| ≤ ε + 2 * (1-q v)) :
    |(∫ v, ψ v * f v) - 2 * ∫ v, g v * f v| ≤
      ε + 2 * (1 - ∫ v, q v * f v) := by
  have hp {h : Velocity → ℝ} (hh : Continuous h) (hu : ∀ v, |h v| ≤ 1) :
      Integrable (fun v => h v * f v) :=
    hf.integrable.bdd_mul hh.aestronglyMeasurable ⟨1,hu⟩
  have h₁ := hp hψ hb
  have h₂ := hp hc.smooth.continuous hc.bound
  have h₃ := hp hd.smooth.continuous hd.bound
  have hi := (hf.integrable.const_mul ε).add''
    ((hf.integrable.sub' h₃).const_mul 2)
  rw [← integral_const_mul,← integral_sub h₁ (h₂.const_mul _)]
  refine abs_integral_le_integral_abs.trans ((integral_mono (h₁.sub' (h₂.const_mul _)).abs hi
    (fun v => ?_)).trans_eq ?_)
  · rw [← mul_assoc,← sub_mul,abs_mul,abs_of_nonneg (hf.nonneg v)]
    exact (mul_le_mul_of_nonneg_right (ha v) (hf.nonneg v)).trans_eq (by ring)
  rw [integral_add (hf.integrable.const_mul ε) ((hf.integrable.sub' h₃).const_mul 2),
    integral_const_mul,integral_const_mul,integral_sub hf.integrable h₃,hf.mass, mul_one]

theorem sample_error (hn : 0 < n) {q : Velocity → ℝ}
    (ha : ∀ v, |ψ v - 2 * g v| ≤ ε + 2 * (1-q v)) (V : Configuration n) :
    |empiricalAverage ψ V - 2 * empiricalAverage g V| ≤
      ε + 2 * (1 - empiricalAverage q V) := by
  have ht : (0:ℝ) < n := by exact_mod_cast hn
  rw [empiricalAverage,empiricalAverage,empiricalAverage,← mul_div_assoc,← sub_div,
    abs_div,abs_of_pos ht,div_le_iff₀ ht,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun i _ => ha (V i))).trans_eq ?_)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem fluctuation {z z' x x' y y' : ℝ}
    (ha : |x - 2*y| ≤ ε + 2*(1-z))
    (hb : |x' - 2*y'| ≤ ε + 2*(1-z')) (hc : 1-z' ≤ ε) :
    (x-x')^2 ≤ 12*(y-y')^2 + 12*(z-z')^2 + 108*ε^2 := by
  have hh : |x-x'| ≤ 2*|y-y'| + 2*|z-z'| + 6*ε := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp ha
    obtain ⟨h₃,h₄⟩ := abs_le.mp hb
    exact abs_le.mpr
      ⟨by linarith only [h₁,h₄,hc,neg_le_abs (y-y'),neg_le_abs (z-z')],
       by linarith only [h₂,h₃,hc,le_abs_self (y-y'),neg_le_abs (z-z')]⟩
  have hu := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at hu
  refine hu.trans ?_
  nlinarith only [sq_nonneg (2*|y-y'|-2*|z-z'|),sq_nonneg (2*|y-y'|-6*ε),
    sq_nonneg (2*|z-z'|-6*ε),sq_abs (y-y'),sq_abs (z-z')]

end Action

end Continuation.PairLimit
end FengWangKac.Boltzmann
