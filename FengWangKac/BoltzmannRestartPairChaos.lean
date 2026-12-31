import FengWangKac.BoltzmannRestartPairTails

/-! # A sufficient condition involving one pair of independent velocities -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.Restart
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
open Sharp.Rosenthal
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {Z₀ : ℝ → ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}
variable {size : ℕ → ℕ} {m₀ j₁ k₁ : ℕ} {J : ℝ → ℝ} {probeSeq : ℕ → ℝ → ℝ}
variable {defect : ℕ → ℕ → ℝ}

open Sample Partial.Smoothing

variable {e : ℕ → ℝ → ℝ}

theorem PairTails.nonneg (he : PairTails W u s T J e) (n : ℕ) :
    0 ≤ accumulated (e n) (T-s) := by
  unfold accumulated
  refine integral_nonneg_of_ae ?_
  filter_upwards [he.upper n,he.envelope.positive] with t ht hp
  exact (mul_nonneg hp.le (integral_nonneg (fun p => le_max_right _ _))).trans ht

theorem PairTails.implies (he : PairTails (full b γ) u s T J e)
    (h : P.Limit φ u) (hp : ∀ t ≥ 0, PositiveDensity (u t)) (hs : 0 ≤ s) :
    Tails (full b γ) u s T logSize (clock J) := by
  refine ⟨Integrable.const_mul he.envelope.integrable 1024,
    he.envelope.positive.mono (fun _ ht => mul_nonneg (by norm_num) ht.le),?_,?_⟩
  · intro k _
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact (total_bound h hp hs he hn _).integrable
  intro k hk
  have hz : Fast logSize (fun _ => 0) := by intro j _; simp
  have ha := (fast_cost hz (fun _ => le_rfl)).scale 16
  have hb := (he.small.grow he.nonneg (w₀ := fun n => (n:ℝ)^2)
    (fun _ _ => ⟨sq_nonneg _,le_rfl⟩)).scale 16
  have hc := fast_sign hk
  have hd := ha (3*k) (by omega)
  have hd' := hb (3*k) (by omega)
  simp only [Nat.mul_assoc 3] at hd hd'
  have ht := ((hc.add hd).const_mul (accumulated J (T-s))).add hd'
  simp only [add_zero,mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun n =>
    mul_nonneg (by positivity) (integral_nonneg (fun _ => le_max_right _ _))) ?_ ht
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hl := (total_bound h hp hs he hn (2*k*logSize n)).le
  refine le_trans (mul_le_mul_of_nonneg_left hl
    (by positivity : (0:ℝ) ≤ 2^(3*(k*logSize n)))) (le_of_eq ?_)
  unfold accumulated
  ring

def PairCriterion (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) : Prop :=
  ∀ s T : ℝ, 0 < s → s < T → ∃ J e, PairTails (full b γ) u s T J e

/-- Only a two-velocity integral and its positive-time decay enter this
criterion. It is independent of the laws of the correlated particles. -/
theorem pair_chaos (h : P.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (he : PairCriterion b γ (version P φ)) :
    UniformChaos (particles hf.slice hb.folded hγ) u := by
  refine chaos h hf hb hγ ?_
  intro s T hs ht
  obtain ⟨J,e,hJ⟩ := he s T hs ht
  exact ⟨clock J,hJ.implies (version_limit h) (fun _ h₀ => version_density h h₀) hs.le⟩

end Continuation.Fluctuation.Restart
end FengWangKac.Boltzmann
