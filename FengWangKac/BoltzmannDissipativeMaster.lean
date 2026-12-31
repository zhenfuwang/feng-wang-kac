import FengWangKac.BoltzmannDissipativeSum
import FengWangKac.BoltzmannDissipativeEdge

/-! # Master inequality for the dissipative comparison -/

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

theorem Charge.master_le (hc : Charge g D₀) (hp : PositiveDensity g) (hw : W.pair.Bounded L)
    (hn : 2 ≤ n) (hz : Subunit z) :
    2 * (∫ V, tensorDensity g V * value z V * master W (value z) V) ≤
      sumTest W D₀ g (testSquare z) := by
  have h₀ := pairIntegrable_of_bounded hw hp.integrable
  have hi := value_test z (tensorDensity_integrable hp.integrable)
  have hm := (value_meas z).aestronglyMeasurable (μ := volume)
  have h₁ (i j : Fin n) (hij : i ≠ j) :=
    step_test_integrable hw hi hm (value_bound z) hij
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [hc.sum_eq h₀ hp (square_unit hz),pairing_formula W (value z) _ h₁,mul_left_comm,
    pairs_mul _ 2]
  refine mul_le_mul_of_nonneg_left (pairs_mono fun i j hij => ?_)
    (inv_nonneg.mpr (by linarith))
  refine (hc.edge hp hw hij.ne z).trans_eq ?_
  apply integral_congr_ae
  filter_upwards [value_square hz] with V hv
  rw [hv,piece_eq W D₀ hp hij.ne]

theorem stat_adjusted (W : Rate) (D₀ : Event → ℝ) (g : Velocity → ℝ)
    (hn : 2 ≤ n) (V : Configuration n) :
    stat n (adjusted W D₀ g) V = stat n (coefficient W D₀ g) V - ∑ i, projection W g (V i) := by
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have he : 0 < (n:ℝ)-1 := by linarith
  simp only [stat,Sums.pairSum,adjusted,sub_sub,Boltzmann.pairs_sub]
  rw [pair_projection (fun i => projection W g (V i)),mul_sub,inv_mul_cancel_left₀ he.ne']

theorem Charge.stat_int (hc : Charge (u t) D₀) (h : P.Limit φ u)
    (ht : 0 ≤ t) (hp : PositiveDensity (u t)) (hn : 2 ≤ n) :
    Integrable (fun V : Configuration n =>
      stat n (adjusted (full b γ) D₀ (u t)) V * tensorDensity (u t) V) := by
  have ha := hc.sum_int (pair_finite h ht) hp n
  have hb := L1.integrable_coeFn (tensorSlope n (u t) (Viscosity.flux b γ (u t)))
  refine (ha.sub hb).congr ?_
  filter_upwards [tensor_derivative_eq h ht hp n] with V hv
  simp only [Pi.sub_apply,hv,stat_adjusted _ _ _ hn]
  ring

theorem Charge.center_test (hc : Charge (u t) D₀) (h : P.Limit φ u)
    (ht : 0 ≤ t) (hp : PositiveDensity (u t)) (hn : 2 ≤ n) (hz : Subunit z) :
    sumTest (full b γ) D₀ (u t) z -
      pairingL1 z (tensorSlope n (u t) (Viscosity.flux b γ (u t))) =
        ∫ V, z V * (stat n (adjusted (full b γ) D₀ (u t)) V * tensorDensity (u t) V) := by
  have ha := (hc.sum_int (pair_finite h ht) hp n).bdd_mul' (Lp.aestronglyMeasurable _) hz.bound
  have hb := hz.paired (L1.integrable_coeFn (tensorSlope n (u t) (Viscosity.flux b γ (u t))))
  rw [sumTest,pairingL1,← integral_sub ha hb]
  apply integral_congr_ae
  filter_upwards [tensor_derivative_eq h ht hp n] with V hv
  rw [hv,stat_adjusted _ _ _ hn]
  ring

end Continuation.Fluctuation.Dissipative
end FengWangKac.Boltzmann
