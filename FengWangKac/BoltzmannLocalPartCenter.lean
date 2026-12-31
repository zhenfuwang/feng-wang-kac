import FengWangKac.BoltzmannSeparationChaos

/-! # Centering a bounded modification with a small mean -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.LocalPart
open JointEntropyPair Sharp Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix
open Sharp.Rosenthal Restart Dissipative
open Finset Screen Separation
variable {q₀ : Velocity → ℝ}
variable {K₁ : Pair → ℝ}
variable {K₀ : Pair → ℝ} {e₀ : ℕ → ℝ → ℝ}
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {Z₀ : ℝ → ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}
variable {size : ℕ → ℕ} {m₀ j₁ k₁ : ℕ} {J : ℝ → ℝ} {probeSeq : ℕ → ℝ → ℝ}
variable {defect : ℕ → ℕ → ℝ}
variable {z y₀ z₀' x₀' : State n} {W' : Rate} {i₀ : ℕ}
variable {ℓ : Filter ι} [ℓ.IsCountablyGenerated] {U₀ : ι → State n}
variable {D₀ H : Event → ℝ} {G₀ : Pair → ℝ} {e : Event} {Y₀ : Attempt n}

variable [IsProbabilityMeasure μ]

theorem center_level (ht : Rosenthal.Test K₀)
    (hb : ∀ p, |K₀ p| ≤ B) (μ : Measure Velocity) [IsProbabilityMeasure μ] (p : Pair) :
    |Rosenthal.center μ K₀ p| ≤ 4*B := by
  have hm (v) : |Rosenthal.rowMean μ K₀ v| ≤ B :=
    abs_integral_le_integral_abs.trans ((integral_mono ((row ht v).integ μ).abs
      (integrable_const B) (fun _ => hb _)).trans_eq (by simp))
  have hg : |∫ w, K₀ w ∂μ.prod μ| ≤ B :=
    abs_integral_le_integral_abs.trans ((integral_mono (ht.integ (μ.prod μ)).abs
      (integrable_const B) hb).trans_eq (by simp))
  unfold Rosenthal.center
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hg,abs_le.mp (hb p),
    abs_le.mp (hm p.1),abs_le.mp (hm p.2)]

theorem center_moment (ht : Rosenthal.Test K₀)
    (he : Expected (μ.prod μ) (fun p => K₀ p ^ 2) (1/4)) :
    Expected (μ.prod μ) (fun p => Rosenthal.center μ K₀ p ^ 2) 1 := by
  have hi := ((center_test ht μ).pow 2).integ (μ.prod μ)
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  refine (center_variance ht μ).trans ?_
  have hu := he.le
  rw [integral_prod _ he.integrable] at hu
  change Rosenthal.variance μ K₀ ≤ 1/4 at hu
  linarith only [hu]

/-- The original projected kernel has mean zero. A nonnegative mean of
the replacement is helpful when bounding the statistic from above. -/
structure Patch (μ : Measure Velocity) (n : ℕ) (a : ℝ) (K₀ : Pair → ℝ)
    (q₀ : Velocity → ℝ) : Prop where
  test : Rosenthal.Test K₀
  symmetric : ∀ v w, K₀ (v,w) = K₀ (w,v)
  pointwise : ∀ p, |K₀ p| ≤ √(Growing.level a n)/4
  moment : Expected (μ.prod μ) (fun p => K₀ p ^ 2) (1/4)
  mean : (∫ p, K₀ p ∂μ.prod μ) ∈ Set.Icc (0:ℝ) (n:ℝ)⁻¹
  projection : Measurable q₀
  zero : Integrable q₀ μ ∧ (∫ v, q₀ v ∂μ) = 0
  small : ∀ᵐ v ∂μ, |Rosenthal.rowMean μ K₀ v - q₀ v| ≤ (√(n:ℝ))⁻¹

def bias (μ : Measure Velocity) (K₀ : Pair → ℝ) (q₀ : Velocity → ℝ) (v : Velocity) :=
  Rosenthal.rowMean μ K₀ v - q₀ v

theorem Patch.drift (hp : Patch μ n a K₀ q₀) (hn : 0 < n) :
    Drift μ n (bias μ K₀ q₀) := by
  have hr : Integrable (Rosenthal.rowMean μ K₀) μ := (hp.test.int μ).integ μ
  refine drift_of_uniform (((hp.test.int μ).meas).sub hp.projection) hn hp.small
    ⟨hr.sub hp.zero.1,?_⟩
  unfold bias
  rw [integral_sub hr hp.zero.1,hp.zero.2,sub_zero]
  unfold Rosenthal.rowMean
  rw [← integral_prod _ (hp.test.integ (μ.prod μ))]
  exact hp.mean.2

theorem Patch.growth (hp : Patch μ n a K₀ q₀) (p : Pair) :
    Rosenthal.center μ K₀ p ^ 2 ≤ Growing.level a n := by
  have hu := center_level hp.test hp.pointwise μ p
  rw [show (4:ℝ)*(√(Growing.level a n)/4) = √(Growing.level a n) by ring] at hu
  have hl : 0 ≤ Growing.level a n := by unfold Growing.level; positivity
  simpa only [sq_abs,Real.sq_sqrt hl] using pow_le_pow_left₀ (abs_nonneg _) hu 2

end Continuation.Fluctuation.LocalPart
end FengWangKac.Boltzmann
