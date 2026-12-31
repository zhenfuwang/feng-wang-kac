import FengWangKac.BoltzmannDissipativeKernel

/-! # Consistency of the adjusted pair multipliers under angular cutoff -/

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

def piece (W : Rate) (D₀ : Event → ℝ) (g : Velocity → ℝ) (i j : Fin n)
    (V : Configuration n) := coefficient W D₀ g (V i,V j) * tensorDensity g V

theorem piece_eq (W : Rate) (D₀ : Event → ℝ) (hp : PositiveDensity g)
    (hij : i ≠ j) (V : Configuration n) :
    piece W D₀ g i j V = rateIntegral W D₀ (extract i j V) *
        remaining g (separate hij V).2 := by
  have hp' : 0 < product g g (extract i j V) := mul_pos (hp.pos _) (hp.pos _)
  change rateIntegral W D₀ (extract i j V) / product g g (extract i j V) * tensorDensity g V = _
  rw [split_product hij,← mul_assoc,div_mul_cancel₀ _ hp'.ne']

theorem Charge.piece_int (hc : Charge g D₀) (hi : PairIntegrable W g)
    (hp : PositiveDensity g) (hij : i ≠ j) : Integrable (piece W D₀ g i j) :=
  (hc.tensor_int hi hp hij).congr (ae_of_all _ (fun V => (piece_eq W D₀ hp hij V).symm))

theorem Charge.piece_gap (hc : Charge g D₀) (hi : PairIntegrable W g)
    (hj : PairIntegrable W' g) (hp : PositiveDensity g) (hij : i ≠ j) :
    (∫ V, ‖piece W D₀ g i j V - piece W' D₀ g i j V‖) ≤ discrepancy W W' g := by
  refine le_trans ?_ (hc.gap hi hj)
  rw [← integrate_pair hij hp.mass (fun p => ‖rateIntegral W D₀ p - rateIntegral W' D₀ p‖)]
  refine le_of_eq (integral_congr_ae ?_)
  filter_upwards with V
  rw [piece_eq W _ hp hij,piece_eq W' _ hp hij,← sub_mul,norm_mul,
    Real.norm_of_nonneg (show 0 ≤ remaining g (separate hij V).2 from
      Finset.prod_nonneg fun _ _ => (hp.pos _).le)]

theorem Charge.tested_piece (hc : Charge g D₀) (hi : PairIntegrable W g)
    (hj : PairIntegrable W' g) (hp : PositiveDensity g) (hij : i ≠ j) (hz : Subunit z) :
    (∫ V, z V * piece W' D₀ g i j V) ≤
      (∫ V, z V * piece W D₀ g i j V) + discrepancy W W' g := by
  simp only [mul_comm (z _)]
  have he := (hz.contract (hc.piece_int hi hp hij) (hc.piece_int hj hp hij)).trans
    (hc.piece_gap hi hj hp hij)
  rw [dist_comm,Real.dist_eq] at he
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans he)

end Continuation.Fluctuation.Dissipative
end FengWangKac.Boltzmann
