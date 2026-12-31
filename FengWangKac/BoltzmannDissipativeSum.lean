import FengWangKac.BoltzmannDissipativePrice

/-! # Summing the adjusted pair multipliers against a bounded test -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.Dissipative
open JointEntropyPair Sharp Sums InformationTheory LongTime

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
open Sharp.Rosenthal Restart
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {Z₀ : ℝ → ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}
variable {size : ℕ → ℕ} {m₀ j₁ k₁ : ℕ} {J : ℝ → ℝ} {probeSeq : ℕ → ℝ → ℝ}
variable {defect : ℕ → ℕ → ℝ}
variable {z y₀ z₀' x₀' : State n} {W' : Rate} {i₀ : ℕ}
variable {ℓ : Filter ι} [ℓ.IsCountablyGenerated] {U₀ : ι → State n}
variable {D₀ H : Event → ℝ} {G₀ : Pair → ℝ} {e : Event} {Y₀ : Attempt n}

def sumTest (W : Rate) (D₀ : Event → ℝ) (g : Velocity → ℝ) (z : State n) :=
  ∫ V, z V * (stat n (coefficient W D₀ g) V * tensorDensity g V)

theorem Charge.sum_int (hc : Charge g D₀) (hi : PairIntegrable W g)
    (hp : PositiveDensity g) (n : ℕ) :
    Integrable (fun V : Configuration n => stat n (coefficient W D₀ g) V * tensorDensity g V) := by
  have hh := (integrable_pairs (H := piece (n := n) W D₀ g)
    (fun _ _ h => hc.piece_int hi hp h.ne)).const_mul (((n:ℝ)-1)⁻¹)
  refine hh.congr (ae_of_all _ fun V => ?_)
  simp only [stat,Sums.pairSum]
  rw [mul_assoc (((n:ℝ)-1)⁻¹),mul_comm (pairs _),pairs_mul _ (tensorDensity g V)]
  refine congrArg (((n:ℝ)-1)⁻¹ * ·) (pairs_agree fun i j _ => ?_)
  exact mul_comm _ _

theorem Charge.sum_eq (hc : Charge g D₀) (hi : PairIntegrable W g)
    (hp : PositiveDensity g) (hz : Subunit z) :
    sumTest W D₀ g z = ((n:ℝ)-1)⁻¹ *
      pairs (fun i j => ∫ V, z V * piece W D₀ g i j V) := by
  have hu (i j : Fin n) (hij : i < j) : Integrable (fun V => z V * piece W D₀ g i j V) :=
    (hc.piece_int hi hp hij.ne).bdd_mul' (Lp.aestronglyMeasurable _) hz.bound
  rw [sumTest,← integral_pairs hu,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun V => ?_)
  simp only [stat,Sums.pairSum]
  rw [mul_assoc (((n:ℝ)-1)⁻¹),mul_comm (pairs _),pairs_mul,mul_left_comm,
    pairs_mul _ (z V)]
  exact congrArg (_ * ·) (pairs_agree fun i j _ => congrArg (z V * ·) (mul_comm _ _))

theorem Charge.sum_gap (hc : Charge g D₀) (hi : PairIntegrable W g)
    (hj : PairIntegrable W' g) (hp : PositiveDensity g) (hn : 2 ≤ n) (hz : Subunit z) :
    sumTest W' D₀ g z ≤ sumTest W D₀ g z + n * (discrepancy W W' g / 2) := by
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have he : 0 < (n:ℝ)-1 := by linarith
  rw [hc.sum_eq hi hp hz,hc.sum_eq hj hp hz]
  refine (mul_le_mul_of_nonneg_left (pairs_mono (fun _ _ h =>
    hc.tested_piece hi hj hp h.ne hz)) (inv_pos.mpr he).le).trans_eq ?_
  rw [Sums.pairs_add,constant_pairs,mul_add,inv_mul_cancel_left₀ he.ne']

end Continuation.Fluctuation.Dissipative
end FengWangKac.Boltzmann
