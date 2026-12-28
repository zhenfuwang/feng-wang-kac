import FengWangKac.BoltzmannAppendixCauchy

/-! # Solving the regularized nonlinear equation by an absolutely convergent expansion -/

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

theorem rhs_scale (ρ : Measure ℝ) (γ a r s : ℝ) (f g : Velocity → ℝ) (v : Velocity) :
    rhs ρ γ a (fun w => r * f w) (fun w => s * g w) v = r*s*rhs ρ γ a f g v := by
  unfold rhs trilinear
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  unfold spinFlux spinGain spinLoss
  ring

def expansion (ρ : Measure ℝ) (γ a : ℝ) (h : Velocity → ℝ) :=
  series (coefficient ρ γ a h)

theorem expansion_zero (ρ : Measure ℝ) (γ a : ℝ) (h : Velocity → ℝ) :
    expansion ρ γ a h 0 = h := by
  rw [expansion,series_zero,coefficient]

variable [IsFiniteMeasure ρ]

theorem coefficient_major (hγ : VerySoft γ) (hp : MaxwellBounds a Λ)
    (hh : Guard 2 h K L R) (hk : 0 < K) (hl : 1 ≤ L) :
    Major 2 (coefficient ρ γ a h) K (price ρ γ a Λ * K) L R :=
  ⟨hk,mul_pos (zero_lt_one.trans_le (price_one ρ γ a hp.base.pos.le)) hk,
    hl,coefficient_bound hγ hp hh hl⟩

theorem series_rhs (hγ : VerySoft γ) (hp : MaxwellBounds a Λ)
    (hc : Major 2 (coefficient ρ γ a h) K A L R) (ht : |t| * A < 1) :
    series (derived (coefficient ρ γ a h)) t =
      rhs ρ γ a (expansion ρ γ a h t) (expansion ρ γ a h t) := by
  have hs := (summable_geometric_of_lt_one
    (mul_nonneg (abs_nonneg _) hc.growth.le) ht).mul_left K
  funext v
  refine Eq.trans ?_ (collision_tsum (ρ := ρ) hγ hp.base hs
    (fun i => (hc.term (t := t) le_rfl i).cap) v).symm
  unfold series
  refine tsum_congr fun n => ?_
  rw [derived,coefficient_recurrence,Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [← Finset.mem_antidiagonal.mp hij,pow_add]
  exact (rhs_scale ρ γ a _ _ _ _ _).symm

theorem expansion_derivative (hγ : VerySoft γ) (hp : MaxwellBounds a Λ)
    (hc : Major 2 (coefficient ρ γ a h) K A L R) (ht : |t| * A < 1) (v : Velocity) :
    HasDerivAt (fun s => expansion ρ γ a h s v)
      (rhs ρ γ a (expansion ρ γ a h t) (expansion ρ γ a h t) v) t := by
  rw [← series_rhs hγ hp hc ht]
  exact hc.time ht v

end Regularized
end Appendix

end FengWangKac.Boltzmann
