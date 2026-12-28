import FengWangKac.BoltzmannAppendixMinimum

/-! # Lower estimates for the collision integral at signed minima and nonnegative profiles -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}

theorem product_lower (hf : SupBound f K) (hv : f v ≤ 0) (hm : ∀ y, f v ≤ f y)
    (y z : Velocity) : f v*K ≤ f y*f z := by
  rcases le_total 0 (f z) with hz|hz
  · exact (mul_le_mul_of_nonpos_left (le_trans (le_abs_self _) (hf.bound z)) hv).trans
      (mul_le_mul_of_nonneg_right (hm y) hz)
  exact (mul_le_mul_of_nonneg_right (hm z) hf.nonneg).trans
    (by
      rw [mul_comm (f z)]
      exact mul_le_mul_of_nonpos_right (le_trans (le_abs_self _) (hf.bound y)) hz)

def frequency (ρ : Measure ℝ) (γ a Λ : ℝ) :=
  Λ * (ρ.real univ * veilCost a γ)

theorem frequency_nonneg (ρ : Measure ℝ) (γ a : ℝ) (hp : 0 ≤ Λ) :
    0 ≤ frequency ρ γ a Λ :=
  mul_nonneg hp (mul_nonneg measureReal_nonneg (veilCost_nonneg _ _))

variable [IsFiniteMeasure ρ]

theorem rhs_lower (hγ : VerySoft γ) (hp : MaxwellBounds a Λ) (hf : SupBound f K)
    (hc : 0 ≤ C) (he : ∀ y z w, -C ≤ f y*f z - f v*f w) :
    -(C * frequency ρ γ a Λ) ≤ rhs ρ γ a f f v := by
  have hm := spinMajor_expected_prod hγ hp.base.temperature v ρ
  have hb := hm.scale (mul_nonneg hc hp.base.pos.le)
  have hi := flux_integrable (ρ := ρ) hγ hp.base hf hf v
  rw [frequency,← mul_assoc]
  refine (neg_le_neg hb.le).trans ?_
  rw [← integral_neg]
  refine integral_mono hb.integrable.neg hi ?_
  intro z
  have h₁ := (thermal_density hp.base.temperature 0).pos (partner v z.1)
  have h₂ : thermal a 0 (partner v z.1) ≤ Λ * spinMajor a v z.1 :=
    ((le_abs_self _).trans (hp.base.bound _)).trans
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left
        (veil_pos a (partner v z.1)).le (spinWeight_one _)) hp.base.pos.le)
  have h₃ := neg_le_neg (mul_le_mul_of_nonneg_left h₂ hc)
  have h₄ := mul_le_mul_of_nonneg_left
    (he (v+kick z.2 z.1) (partner v z.1-kick z.2 z.1) (partner v z.1)) h₁.le
  simp only [spinFlux,spinGain,spinLoss]
  linarith only [h₃,h₄]

theorem negative_rhs (hγ : VerySoft γ) (hp : MaxwellBounds a Λ) (hf : SupBound f K)
    (hv : f v ≤ 0) (hm : ∀ y, f v ≤ f y) :
    2*K*frequency ρ γ a Λ*f v ≤ rhs ρ γ a f f v := by
  have hk := hf.nonneg
  rw [show 2*K*frequency ρ γ a Λ*f v = -((-f v * (2*K))*frequency ρ γ a Λ) by ring]
  refine rhs_lower hγ hp hf (mul_nonneg (neg_nonneg.mpr hv) (by positivity)) ?_
  intro y z w
  have hw := mul_le_mul_of_nonpos_left (abs_le.mp (hf.bound w)).1 hv
  linarith only [hw,product_lower hf hv hm y z]

theorem positive_rhs (hγ : VerySoft γ) (hp : MaxwellBounds a Λ) (hf : SupBound f K)
    (hn : ∀ y, 0 ≤ f y) (v : Velocity) :
    -(K*frequency ρ γ a Λ) * f v ≤ rhs ρ γ a f f v := by
  rw [show -(K*frequency ρ γ a Λ) * f v = -((f v*K)*frequency ρ γ a Λ) by ring]
  refine rhs_lower hγ hp hf (mul_nonneg (hn v) hf.nonneg) ?_
  intro y z w
  have hw := mul_le_mul_of_nonneg_left (abs_le.mp (hf.bound w)).2 (hn v)
  linarith only [hw,mul_nonneg (hn y) (hn z)]

end Regularized
end Appendix

end FengWangKac.Boltzmann
