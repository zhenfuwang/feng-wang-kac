import FengWangKac.BoltzmannRestartNormalize

/-! # Integrating the one-pair condition along a positive-time window -/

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

open Sample

/-- The left endpoint is positive in the application. The error functions
may majorize the actual two-velocity integrals on exceptional time slices. -/
structure PairTails (W : Rate) (u : ℝ → Velocity → ℝ) (s T : ℝ)
    (J : ℝ → ℝ) (e : ℕ → ℝ → ℝ) : Prop where
  envelope : Envelope W (fun t => u (t+s)) (T-s) J
  finite : ∀ n, IntegrableOn (e n) (Ioc 0 (T-s))
  upper : ∀ n, ∀ᵐ t ∂volume.restrict (Ioc 0 (T-s)),
    J t * tailAt W (u (t+s)) (J t) n ≤ e n t
  small : Fast logSize (fun n => ∫ t in Ioc 0 (T-s), e n t)

variable {e : ℕ → ℝ → ℝ}

def clock (J : ℝ → ℝ) (t : ℝ) := 1024 * J t

theorem price_le (h : P.Limit φ u) (hp : ∀ t ≥ 0, PositiveDensity (u t))
    (hs : 0 ≤ s) (he : PairTails (full b γ) u s T J e) (hn : 2 ≤ n) (r : ℕ) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 (T-s)),
      price (full b γ) u s (clock J) r n t ≤
        J t * (signCost (2*r) + 16 * Sample.cost n 0) + (16*(n:ℝ)^2) * e n t := by
  filter_upwards [he.upper n,he.envelope.positive,he.envelope.square,ae_restrict_mem measurableSet_Ioc]
    with t ht ht₀ he' ht'
  have ht₁ := add_nonneg ht'.1.le hs
  have hd := hp _ ht₁
  have hc := canonical h ht₁ hd
  have hh := spill_le hd hc hn ht₀ he' le_rfl (by positivity : 0 ≤ 2*(r:ℝ))
  rw [price,clock,show (r:ℝ)*(1024*J t) = J t * (512*(2*r)) by ring,
    max_eq_left (spill_nonneg _ _ hd _)]
  refine hh.trans ?_
  unfold Sample.cost
  linarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 16*(n:ℝ)^2)]

theorem total_bound (h : P.Limit φ u) (hp : ∀ t ≥ 0, PositiveDensity (u t))
    (hs : 0 ≤ s) (he : PairTails (full b γ) u s T J e) (hn : 2 ≤ n) (r : ℕ) :
    Expected (volume.restrict (Ioc 0 (T-s))) (price (full b γ) u s (clock J) r n)
      (accumulated J (T-s) * (signCost (2*r) + 16 * Sample.cost n 0) +
        (16*(n:ℝ)^2) * accumulated (e n) (T-s)) := by
  have hi := he.envelope.integrable.mul_const (signCost (2*r) + 16 * Sample.cost n 0)
  have hj := (he.finite n).const_mul (16*(n:ℝ)^2)
  have hm := price_meas (full b γ) h.joint s (measurable_const.mul he.envelope.measurable :
    Measurable (clock J)) r n
  have ht := price_le h hp hs he hn r
  have hh : Expected (volume.restrict (Ioc 0 (T-s)))
      (fun t => J t * (signCost (2*r) + 16 * Sample.cost n 0) + (16*(n:ℝ)^2)*e n t)
      (accumulated J (T-s) * (signCost (2*r) + 16 * Sample.cost n 0) +
        (16*(n:ℝ)^2) * accumulated (e n) (T-s)) := by
    refine ⟨hi.add hj,?_⟩
    rw [integral_add hi hj,integral_mul_const,integral_const_mul]
    exact le_rfl
  exact hh.mono_ae hm (ae_of_all _ (fun _ => le_max_right _ _)) ht

end Continuation.Fluctuation.Restart
end FengWangKac.Boltzmann
