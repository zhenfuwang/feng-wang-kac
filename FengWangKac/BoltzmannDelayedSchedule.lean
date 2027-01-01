import FengWangKac.BoltzmannDelayedObstruction

/-! # Different spatial truncations on successive time intervals -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}
variable {J : ℝ} {W' : Rate} {E : Event → ℝ}

open ParticleFI ParticleFI.Marginal KacFisherPropagation
variable {seq : ℕ → Velocity → ℝ} {ρ₀ : ℝ}
variable {U₀ : ∀ k, ℝ → Configuration k → ℝ} {r₁ : ℕ → ℝ}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : ∀ k, Configuration k → ℝ}
variable {F₁ : ℕ → Configuration k → ℝ} {i j₁ : Fin k}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Λ₀ : DeFinetti Y I} {σ : Direction}
variable {P₁ : Configuration (k+1) → ℝ} {i₁ : Fin (k+1)} {V : Configuration k}

variable {Φ₁ Φ₂ Q Z₁ : ℝ → ℝ} {p₀ : Polynomial ℝ}
variable {A₀ : Mixture b γ f I U₀}
variable {τ₀ a₀ a₁ q₀ q₁ r₂ r₃ : ℝ}
variable {a₀' a₁' q₀' q₁' : Velocity → ℝ} {V₁ : ℝ → Velocity → ℝ}
variable {χ : ℝ → ℝ → ℝ}
variable {A₁ : Velocity → ℝ}

open Fluctuation

variable {K₀ K₁ L₁ B₁ E₁ : ℝ}
variable {D₀ : Parameters γ κ n} {D₁ : ℕ → Parameters γ κ n}
variable {B₂ E₂ : ℝ → ℝ} {X₁ : ℕ → ℝ → ℝ}
open Continuation.PairLimit
namespace Delayed
variable {G₀ : Velocity → Velocity} {P₃ Q₃ Y₀ A₃ α₃ σ₀ : ℝ}
open Sharp.Sobolev
open TopologicalSpace

open Continuation.PairLimit Continuation.Partial
open Real
variable {J₂ A₂ H₂ C₀ L₂ G₂ δ₁ δ₂ : ℝ}
variable {Y₂ P₂ R₂ : ℕ → ℝ}

/-- Backward index order, starting at the latest elapsed time. -/
structure Schedule (Y₂ R₂ : ℕ → ℝ) : Prop where
  times : ∀ i, 0 < Y₂ i
  order : Antitone Y₂
  cut : ∀ i, 0 < R₂ i

def bill (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) (s : ℝ) (Y₂ R₂ : ℕ → ℝ) (i : ℕ) :=
  action b γ u (s+Y₂ (i+1)) (s+Y₂ i) (R₂ i)

def growth (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) (s : ℝ) (Y₂ R₂ : ℕ → ℝ) (n : ℕ) :=
  exp (∑ i ∈ Finset.range n, bill b γ u s Y₂ R₂ i)

def remainder (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) (s : ℝ) (Y₂ R₂ : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, growth b γ u s Y₂ R₂ (i+1) * ((Y₂ i - Y₂ (i+1)) * (R₂ i)^(γ+4))

theorem growth_pos (n : ℕ) : 0 < growth b γ u s Y₂ R₂ n := exp_pos _

theorem growth_succ (n : ℕ) : growth b γ u s Y₂ R₂ (n+1) =
    growth b γ u s Y₂ R₂ n * exp (bill b γ u s Y₂ R₂ n) := by
  rw [growth,growth,Finset.sum_range_succ,exp_add]

theorem action_nn (hl : S.Limit φ u) (hs : 0 ≤ s) (t : ℝ) (hr : 0 < ρ) :
    0 ≤ action b γ u s t ρ := by
  refine mul_nonneg (show 0 ≤ GradientChaos.factor b from mul_nonneg (by norm_num)
    S.base.nonneg) (integral_nonneg_of_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  exact GradientChaos.price_nn hl (hs.trans hy.1.le) hr

theorem stopped (hl : S.Limit φ u) (hs : 0 ≤ s) (ht : s ≤ t) (hT : 0 ≤ T)
    (hr : 0 < ρ) (B : Mixture b γ f I U₀) :
    mixtureGap B u (min T t) ≤ exp (action b γ u s t ρ) *
      (mixtureGap B u (min T s) + (t-s)*error b f γ I * ρ^(γ+4)) := by
  have he := error_nn hl I
  have ha := sub_nonneg.mpr ht
  rcases le_total T s with h|h
  · rw [min_eq_left h,min_eq_left (h.trans ht)]
    have hg := (B.gap_range hl hT).1
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ (t-s)*error b f γ I*ρ^(γ+4))).trans
      (le_mul_of_one_le_left (by positivity) (one_le_exp_iff.mpr (action_nn hl hs _ hr)))
  rw [min_eq_right h]
  have h₀ := le_min h ht
  have hd := sub_nonneg.mpr h₀
  have hg := (B.gap_range hl hs).1
  refine (stability hl hs h₀ hr B).trans (mul_le_mul
    (Real.exp_le_exp.mpr (action_mono hl hs (min_le_right _ _) hr)) ?_
    (by positivity) (exp_pos _).le)
  gcongr
  exact min_le_right _ _

end Delayed
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
