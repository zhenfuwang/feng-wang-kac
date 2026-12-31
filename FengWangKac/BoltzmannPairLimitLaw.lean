import FengWangKac.BoltzmannPairLimitFull

/-! # Two-particle convergence and its integrated consequences -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.PairLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity Partial Partial.Smoothing
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Terminal Appendix
variable {W' : Rate} {z : Event} {H H' : Event → ℝ} {J J' : Pair → ℝ}

def PairConvergence (Z : ∀ n, ℝ → State n) (u : ℝ → Velocity → ℝ) (s : ℝ) : Prop :=
  ∀ J M, Test J M → Tendsto (fun n => mean (Z n s) J) atTop
    (𝓝 (1/2 * ∫ p, product (u s) (u s) p * J p))

def PairLimitAE (Z : ∀ n, ℝ → State n) (u : ℝ → Velocity → ℝ) : Prop :=
  ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), PairConvergence Z u r

theorem integrated_on (hf : LogSlice f c C a A L) (hg : Stationary g d C' a' A')
    (hb : b.Folded) (hγ : VerySoft γ)
    (hp : ∀ᵐ r ∂volume.restrict (Ioc s t), PairConvergence (particles hf hb hγ) u r)
    (hs : 0 ≤ s) (hst : s ≤ t) (hJ : Test H M)
    (hδ : δ ∈ Ioc (0:ℝ) (π/2)) (R : ℝ) (hε : 0 < ε) :
    let J := observable (window b γ δ R) H
    let Z := particles hf hb hγ
    ∀ᶠ n in atTop, (∫ r in s..t, 1/2 * ∫ p, product (u r) (u r) p * J p) - ε ≤
      stationaryAt Z g n s - stationaryAt Z g n t := by
  intro J Z
  obtain ⟨K,hK⟩ := bounded_window hb hγ hδ R
  let Y := fun n r => mean (Z n r) J
  let A := fun r => 1/2 * ∫ p, product (u r) (u r) p * J p
  have hm := hJ.observable hK
  have ha (n) (hn : 2 ≤ n) := physical hf hg hb hγ hn hJ hδ R hs hst
  have hl := (intervals (Y := Y) (X := A) (B := K * (M + (exp M + 1))/2) hst
    ((eventually_ge_atTop 2).mono fun n hn => (ha n hn).1)
    ((eventually_ge_atTop 2).mono fun n hn r hr => by
      have hu := law hf hb hγ hn (hs.trans hr.1.le)
      exact mean_le hm hn hu.integrable (hu.bounds.mono fun _ h => h.1) hu.mass.le)
    (hp.mono fun _ h => h J _ hm)).2
  filter_upwards [eventually_ge_atTop 2,hl.eventually (lt_mem_nhds
    (sub_lt_self (∫ r in s..t, A r) hε))] with n hn he
  exact he.le.trans (ha n hn).2

theorem integrated (hf : LogSlice f c C a A L) (hg : Stationary g d C' a' A')
    (hb : b.Folded) (hγ : VerySoft γ) (hp : PairLimitAE (particles hf hb hγ) u)
    (hs : 0 ≤ s) (hst : s ≤ t) (hJ : Test H M)
    (hδ : δ ∈ Ioc (0:ℝ) (π/2)) (R : ℝ) (hε : 0 < ε) :
    let J := observable (window b γ δ R) H
    let Z := particles hf hb hγ
    ∀ᶠ n in atTop, (∫ r in s..t, 1/2 * ∫ p, product (u r) (u r) p * J p) - ε ≤
      stationaryAt Z g n s - stationaryAt Z g n t :=
  integrated_on hf hg hb hγ (ae_restrict_of_ae_restrict_of_subset
    (fun _ hr => hs.trans_lt hr.1) hp) hs hst hJ hδ R hε

end Continuation.PairLimit
end FengWangKac.Boltzmann
