import FengWangKac.BoltzmannGrowingDecay
import FengWangKac.BoltzmannScreenChaos

/-! # Independent controls for the slow and fast parts of the collision kernel -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.Separation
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
open Finset Screen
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

/-- The first centered term can grow pointwise with the sample size.
Only the second term requires a two-particle tail estimate. -/
structure Components (μ : Measure Velocity) (n : ℕ) (a R A : ℝ)
    (G₀ K₀ K₁ : Pair → ℝ) (h : Velocity → ℝ) : Prop where
  slow : Centered μ K₀
  second : Expected (μ.prod μ) (fun p => K₀ p ^ 2) 1
  growth : ∀ p, K₀ p ^ 2 ≤ Growing.level a n
  fast : Centered μ K₁
  moment : Expected (μ.prod μ) (fun p => K₁ p ^ 2) 1
  tail : R * Sample.pairTail μ n K₁ ≤ A
  correction : Drift μ n h
  compare : ∀ᵐ p ∂μ.prod μ, G₀ p ≤ R * ((K₀ p + K₁ p) + (h p.1 + h p.2))

theorem stat_add (K₀ K₁ : Pair → ℝ) (V : Configuration n) :
    stat n (fun p => K₀ p + K₁ p) V = stat n K₀ V + stat n K₁ V := by
  unfold stat Sums.pairSum
  rw [Sums.pairs_add,mul_add]

def rateCost (a : ℝ) (n : ℕ) (s : ℝ) :=
  3*Sample.signCost s + 16*Growing.expense n (Growing.level a n) + 16*Sample.cost n 0

theorem rate_nonneg (a : ℝ) (n : ℕ) (s : ℝ) : 0 ≤ rateCost a n s := by
  have hg := Growing.expense_nonneg n a
  have hc := Sample.cost_nonneg n le_rfl
  unfold rateCost Sample.signCost
  positivity

theorem Components.estimate [IsProbabilityMeasure μ] (he : Components μ n a R A G₀ K₀ K₁ h)
    (hn : 2 ≤ n) (hr : 0 ≤ R) (hs : 0 ≤ s) (hm : Measurable G₀) :
    Expected (law μ n) (fun V => max (stat n G₀ V - R*(1025*s)) 0)
      (R * rateCost a n s + (16*(n:ℝ)^2)*A) := by
  have ha := Growing.bound he.slow hn (Growing.level_pos (by omega) a) he.second he.growth hs
  have hb := Sample.bound he.fast hn he.moment le_rfl hs
  have hd := he.correction.tail (by omega) s
  refine ((((ha.add hb).add hd).scale hr).trans ?_).mono_ae
    (((stat_measurable hm n).sub_const _).max measurable_const)
    (ae_of_all _ (fun _ => le_max_right _ _)) ?_
  · unfold rateCost Sample.cost
    linarith only [mul_le_mul_of_nonneg_left he.tail (by positivity : 0 ≤ 16*(n:ℝ)^2)]
  filter_upwards [stat_upper hn he.compare] with V hV
  rw [stat_add] at hV
  refine max_le ?_ (mul_nonneg hr (add_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)))
  refine (sub_le_sub hV (le_refl (R*(1025*s)))).trans ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (by
    linarith only [le_abs_self (stat n K₀ V),le_abs_self (stat n K₁ V),
      le_max_left (|stat n K₀ V| - 512*s) 0,le_max_left (|stat n K₁ V| - 512*s) 0,
      le_max_left ((∑ i, h (V i)) - s) 0]) hr

end Continuation.Fluctuation.Separation
end FengWangKac.Boltzmann
