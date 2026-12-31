import FengWangKac.BoltzmannPredictRow

/-! # Integrating conditional bounds without a positive lower bound on the prefix density -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Late
open Continuation Continuation.PairLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {m : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
variable {I J B' : ℝ}
variable {ρ : Velocity → ℝ} {q₁ : Velocity → ℝ} {q₂ H : Pair → ℝ}
variable {hf : PositiveDensity f} {hg : PositiveDensity g}
variable {E : Type*} [MeasurableSpace E] {π₀ : Measure E}
variable {D₀ : Jump π₀} {y : E → ℝ} {U : E × Direction → ℝ} {P : Event → ℝ}
open ParticleFI ParticleFI.Marginal
variable {a₀ j₀ k₀ n₀ : ℕ} {i₀ i₁ : Fin m}
variable {e : Fin j₀ ⊕ Fin m ≃ Fin n}

def conditionalCharge (F : Configuration n → ℝ) (hj : j₀ ≤ n)
    (D : (Configuration (n-j₀) → ℝ) → ℝ) (x : Configuration j₀) :=
  marginalDensity hj F x * D (remainderLaw hj F x)

theorem row_increment (hs : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity g))
    (hg : PositiveDensity g) (hi : FisherLaw F I) (hm : MomentBound F δ M)
    (hj : j₀+1 ≤ n) (i : Fin (n-j₀)) (hC : 0 ≤ C)
    {D : (Configuration (n-j₀) → ℝ) → ℝ} (hr : RowBound g δ C i D)
    (hd : Expected volume (conditionalCharge F (show j₀ ≤ n by omega) D) B) :
    blockStep (blockD F g) j₀ ≤ C * (1 + I^2 + M) + B := by
  have hk : j₀ ≤ n := by omega
  let P := marginalDensity hk F
  let Q := remainderLaw hk F
  obtain ⟨J,hJ,hc⟩ := row_cost hs hF hg hi hj
  obtain ⟨ha,hb⟩ := conditional_block hs hF hg hk hj
  have hp : Expected volume P 1 := ⟨(hF.marginal hg hk).integrable_left,(hF.marginal hg hk).mass.le⟩
  have hu := hm (tailIndex (splitAt hk) i)
  obtain ⟨h₁,h₂,h₃⟩ := section_mean hF hg (splitAt hk) i (g := weight δ) hu.integrable
  have ht : Expected volume (fun x => P x * marginalMean (Q x) i (weight δ)) M :=
    ⟨h₁,h₂.trans_le hu.le⟩
  have he := (((hp.add hJ).add ht).scale hC).add hd
  rw [blockStep,← hb,conditionalMean,dif_pos hk]
  refine le_trans (integral_mono_ae ha he.integrable ?_) he.le
  filter_upwards [hc,h₃,conditional_law hs hF hg hk] with x hxc hxt hx
  change P x * blockD (Q x) g 1 ≤ C * (P x + J x + P x * marginalMean (Q x) i (weight δ)) +
      P x * D (Q x)
  rcases (show 0 ≤ P x from hx.1).eq_or_lt with hz|hz
  · rw [← hz]
    simp only [zero_mul,zero_add,add_zero]
    exact mul_nonneg hC hxc.1
  have hh := hr (Q x) _ hx.2.1 (hx.2.2 hz)
    (mul_nonneg (inv_nonneg.mpr hz.le) hxc.1) (hxc.2 hz) (hxt hz)
  refine (mul_le_mul_of_nonneg_left hh hz.le).trans_eq ?_
  change P x * (C * (1 + (P x)⁻¹ * J x + marginalMean (Q x) i (weight δ)) + D (Q x)) = _
  rw [mul_add,mul_left_comm (P x) C,mul_add (P x),mul_add (P x),mul_one,mul_inv_cancel_left₀ hz.ne']

end Late
end FengWangKac.Boltzmann
