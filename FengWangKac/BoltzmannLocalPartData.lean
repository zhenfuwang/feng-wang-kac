import FengWangKac.BoltzmannLocalPartScale

/-! # Normalized local hypotheses and the square estimate for the replacement -/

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

def raw (W : Rate) (g : Velocity → ℝ) (r R : ℝ) (p : Pair) :=
  R⁻¹ * Boltzmann.excess (W.near r) g p

/-- These conditions use only one velocity at a time, uniformly in its
partner. The ball estimate is at the relative speed scale N^(-1/3). -/
structure Bounds (W : Rate) (hg : PositiveDensity g) (n : ℕ) (r α B L R : ℝ) : Prop where
  size : 1 ≤ B
  radius_le : radius n ≤ r
  raw_bound : ∀ p, radius n < speed p →
    |raw W g r R p| ≤ √(Growing.level (saving α) n)/4
  cutoff : R⁻¹ * L ∈ Set.Icc (0:ℝ) (1/(4*B))
  close : ∀ v, Expected (hg.law : Measure Velocity) (fun w => closePair (radius n) (v,w))
    (B * (n:ℝ)⁻¹)
  second : ∀ v, Expected (hg.law : Measure Velocity) (fun w => raw W g r R (v,w) ^ 2)
    (1/(16*B))

variable {hg : PositiveDensity g}

theorem local_eq (W : Rate) (g : Velocity → ℝ) (r δ L R : ℝ) (p : Pair) :
    localKernel W g r δ L R p =
      if speed p ≤ δ then R⁻¹ * L else raw W g r R p := by
  rw [localKernel,replace_eq,mul_ite]
  rfl

theorem Bounds.small (he : Bounds W hg n r α B L R) : R⁻¹ * L ≤ 1/4 := by
  exact he.cutoff.2.trans (one_div_le_one_div_of_le (by norm_num) (by linarith [he.size]))

theorem Bounds.uniform (he : Bounds W hg n r α B L R) (hn : 0 < n) (hα : 0 ≤ α) (p : Pair) :
    |localKernel W g r (radius n) L R p| ≤ √(Growing.level (saving α) n)/4 := by
  rw [local_eq]
  split
  · rw [abs_of_nonneg he.cutoff.1]
    exact he.small.trans (by linarith only [level_lower hn hα])
  next h => exact he.raw_bound p (lt_of_not_ge h)

theorem Bounds.test (he : Bounds W hg n r α B L R) (hn : 0 < n) (hα : 0 ≤ α)
    (hm : Measurable g) : Rosenthal.Test (localKernel W g r (radius n) L R) :=
  ⟨local_meas hg hm _ _ _ _ _,_,he.uniform hn hα⟩

theorem Bounds.moment (he : Bounds W hg n r α B L R) (hn : 0 < n) (hα : 0 ≤ α)
    (hm : Measurable g) :
    Expected (pairReference hg) (fun p => localKernel W g r (radius n) L R p ^ 2) (1/4) := by
  have ht := he.test hn hα hm
  have hi := (ht.pow 2).integ (pairReference hg)
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  refine (integral_mono hi.integral_prod_left (integrable_const (1/4:ℝ)) (fun v => ?_)).trans_eq
    (by simp)
  have hx := (Expected.const (hg.law : Measure Velocity) ((1/4:ℝ)^2)).add (he.second v)
  refine ((hx.mono (P := fun w => localKernel W g r (radius n) L R (v,w) ^ 2)
    ((ht.meas.comp (measurable_const.prodMk measurable_id)).pow_const _) (fun _ => sq_nonneg _)
    ?_).le).trans ?_
  swap
  · have h : 1/(16*B) ≤ 1/16 := one_div_le_one_div_of_le (by norm_num) (by linarith [he.size])
    linarith
  intro w
  dsimp only
  rw [local_eq]
  split
  · exact (pow_le_pow_left₀ he.cutoff.1 he.small 2).trans (le_add_of_nonneg_right (sq_nonneg _))
  exact le_add_of_nonneg_left (sq_nonneg _)

end Continuation.Fluctuation.LocalPart
end FengWangKac.Boltzmann
