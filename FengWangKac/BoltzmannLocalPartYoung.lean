import FengWangKac.BoltzmannLocalPartData

/-! # Balancing the small-ball probability with the conditional second moment -/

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

theorem young (hB : 0 < B) (ht : 0 < t) (x : ℝ) :
    |x| ≤ t/(4*B) + B/t * x^2 := by
  field_simp
  linarith only [sq_nonneg (t-2*B*|x|),congrArg (fun z => B^2*z) (sq_abs x)]

theorem payment_bound (hB : 0 < B) (hn : 0 < n) :
    (1/(4*B) + √(n:ℝ)/(4*B)) * (B * (n:ℝ)⁻¹) +
      B/√(n:ℝ) * (1/(16*B)) ≤ (√(n:ℝ))⁻¹ := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ht : 1 ≤ √(n:ℝ) := Real.one_le_sqrt.mpr hn'
  have ht' : 0 < √(n:ℝ) := by positivity
  field_simp
  nlinarith only [ht,hn',Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]

variable {hg : PositiveDensity g}

theorem Bounds.price (he : Bounds W hg n r α B L R) (hn : 0 < n) (p : Pair) :
    |localKernel W g r (radius n) L R p - raw W g r R p| ≤
      (1/(4*B) + √(n:ℝ)/(4*B))*closePair (radius n) p +
        B/√(n:ℝ) * raw W g r R p ^ 2 := by
  have hB : 0 < B := zero_lt_one.trans_le he.size
  rw [local_eq,closePair]
  split
  · rw [mul_one]
    have ha := young hB (by positivity : 0 < √(n:ℝ)) (raw W g r R p)
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg he.cutoff.1]
    linarith only [he.cutoff.2,ha]
  simp only [sub_self,abs_zero,mul_zero,zero_add]
  positivity

theorem Bounds.difference (he : Bounds W hg n r α B L R) (hn : 0 < n) (hα : 0 ≤ α)
    (hm : Measurable g) (v : Velocity) :
    |Rosenthal.rowMean (hg.law : Measure Velocity) (localKernel W g r (radius n) L R) v -
      localProjection W g r R v| ≤ (√(n:ℝ))⁻¹ := by
  have ht := he.test hn hα hm
  have hk := (row ht v).integ (hg.law : Measure Velocity)
  have hr : Measurable (fun w => raw W g r R (v,w)) :=
    measurable_const.mul ((measurable_excess hg hm _).comp (measurable_const.prodMk measurable_id))
  have hx : Integrable (fun w => raw W g r R (v,w)) (hg.law : Measure Velocity) :=
    ((memLp_two_iff_integrable_sq hr.aestronglyMeasurable).mpr
      (he.second v).integrable).integrable (by norm_num)
  have hp : localProjection W g r R v =
      ∫ w, raw W g r R (v,w) ∂(hg.law : Measure Velocity) := by
    unfold localProjection raw projection
    rw [integral_const_mul,PositiveDensity.integral_law]
  have hB : 0 < B := zero_lt_one.trans_le he.size
  have ha := ((he.close v).scale (by positivity :
    0 ≤ 1/(4*B) + √(n:ℝ)/(4*B))).add ((he.second v).scale (by positivity : 0 ≤ B/√(n:ℝ)))
  rw [hp,Rosenthal.rowMean,← integral_sub hk hx,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ha.integrable ?_).trans (ha.le.trans (payment_bound hB hn))
  filter_upwards with w
  exact (Real.norm_eq_abs _).le.trans (he.price hn _)

end Continuation.Fluctuation.LocalPart
end FengWangKac.Boltzmann
