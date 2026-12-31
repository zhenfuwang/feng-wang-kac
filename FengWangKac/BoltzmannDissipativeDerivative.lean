import FengWangKac.BoltzmannDissipativeMaster

/-! # An upper tail bound for the backward squared moment -/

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

def excessCost (W : Rate) (D₀ : Event → ℝ) (g : Velocity → ℝ) (n : ℕ) (r : ℝ) :=
  ∫ V : Configuration n, max (stat n (adjusted W D₀ g) V - r) 0 * tensorDensity g V

theorem excess_nonneg (W : Rate) (D₀ : Event → ℝ) (hp : PositiveDensity g) (n : ℕ) (r : ℝ) :
    0 ≤ excessCost W D₀ g n r :=
  integral_nonneg (fun V => mul_nonneg (le_max_right _ _) (tensorDensity_pos hp.pos V).le)

theorem Charge.budget (hc : Charge (u t) D₀) (h : P.Limit φ u)
    (ht : 0 ≤ t) (hp : PositiveDensity (u t)) (hn : 2 ≤ n) (hz : Subunit z) (r : ℝ) :
    sumTest (full b γ) D₀ (u t) z -
      pairingL1 z (tensorSlope n (u t) (Viscosity.flux b γ (u t))) ≤
        r * pairingL1 z (tensorClass n (u t)) + excessCost (full b γ) D₀ (u t) n r := by
  let S := stat (n := n) n (adjusted (full b γ) D₀ (u t))
  let U := tensorDensity (N := n) (u t)
  have hi := hc.stat_int h ht hp hn
  have hj := (tensorDensity_integrable (N := n) hp.integrable).const_mul r
  have he : Integrable (fun V => max (S V - r) 0 * U V) := by
    refine ((hi.sub hj).sup (integrable_zero _ _ _)).congr (ae_of_all _ fun V => ?_)
    change max (S V * U V - r * U V) 0 = max (S V - r) 0 * U V
    rw [max_mul_of_nonneg _ _ (show 0 ≤ U V from (tensorDensity_pos hp.pos V).le),zero_mul,sub_mul]
  have ha := hi.bdd_mul' (Lp.aestronglyMeasurable z) hz.bound
  have hb := (hz.paired (L1.integrable_coeFn (tensorClass n (u t)))).const_mul r
  rw [hc.center_test h ht hp hn hz,pairingL1,excessCost,← integral_const_mul,
    ← integral_add hb he]
  refine integral_mono_ae ha (hb.add he) ?_
  filter_upwards [hz,tensorClass_eq hp.integrable n] with V hv hw
  change z V * (S V * U V) ≤ r * (tensorClass n (u t) V * z V) + max (S V - r) 0 * U V
  rw [hw,← sub_le_iff_le_add']
  have hh := (mul_le_mul_of_nonneg_right (le_max_left (S V-r) 0) hv.1).trans
    (mul_le_of_le_one_right (le_max_right _ _) hv.2)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hh (tensorDensity_pos hp.pos V).le)
  unfold U
  ring

theorem Charge.derivative (hc : Charge (u t) D₀) (h : P.Limit φ u)
    (ht : t ∈ Ioo 0 T) (hp : PositiveDensity (u t)) (hn : 2 ≤ n)
    (hw : W.pair.Bounded L) (B₀ : Fluctuation.Terminal n) (r : ℝ) :
    -deriv (moment B₀ hn hw u T) t ≤ r * moment B₀ hn hw u T t +
      (excessCost (full b γ) D₀ (u t) n r + n * (discrepancy (full b γ) W (u t) / 2)) := by
  have hz := backward_subunit B₀ hn hw ht.2.le
  have ha := hc.master_le hp hw hn hz
  have hb := hc.sum_gap (pair_finite h ht.1.le) (pairIntegrable_of_bounded hw hp.integrable)
    hp hn (square_unit hz)
  have hd := hc.budget h ht.1.le hp hn (square_unit hz) r
  rw [(moment_derivative B₀ hn hw h ht hp).deriv]
  unfold moment
  linarith only [ha,hb,hd]

end Continuation.Fluctuation.Dissipative
end FengWangKac.Boltzmann
