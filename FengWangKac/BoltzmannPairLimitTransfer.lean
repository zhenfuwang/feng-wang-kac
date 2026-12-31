import FengWangKac.BoltzmannPairLimitUpper
import FengWangKac.BoltzmannHSLtWeak

/-! # Uniform entropic chaos from narrow two-particle convergence almost everywhere -/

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

theorem point_ae (hP : P.Limit φ u) (hf : Datum f C a L)
    (hb : b.Folded) (hγ : VerySoft γ)
    (hp : PairLimitAE (particles hf.slice hb hγ) (version P φ)) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), CompactChaos.Point (particles hf.slice hb hγ) u t := by
  filter_upwards [hp,ae_restrict_mem measurableSet_Ioi] with t h ht
  exact (CompactChaos.point_ae hP (le_of_lt ht)).mpr
    (at_time hP hf hb hγ hp (le_of_lt ht) h)

/-- No time regularity of the two-particle convergence, no convergence of entropy
and no quantitative estimate on that convergence are required. -/
theorem transfer (hP : P.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hp : WeakPairLimitAE (particles hf.slice hb.folded hγ) u) :
    UniformChaos (particles hf.slice hb.folded hγ) u := by
  have hd := WeakPairLimitAE.upgrade hf.slice hb.folded hγ hP.density hp
  exact (CompactChaos.iff_ae hP hf hb hγ).mpr (point_ae hP hf hb.folded hγ (hd.version hP))

theorem conclusions (hP : P.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hp : WeakPairLimitAE (particles hf.slice hb.folded hγ) u) :
    let Z := particles hf.slice hb.folded hγ
    (∀ n, 2 ≤ n → WeakMaster b γ f C a (fun t => Z n t)) ∧
    (∀ n, 2 ≤ n → ∀ t, 0 ≤ t → EntropyPair (Z n t) (tensorDensity (u t))) ∧
    Tendsto (supremum (entropyAt Z u)) atTop (𝓝 0) ∧
    ∀ j, 0 < j → Tendsto (supremum (marginalDistance Z u j)) atTop (𝓝 0) := by
  have hh := transfer hP hf hb hγ hp
  refine ⟨?_,hh.finite,hh.limit,hh.marginals⟩
  intro n hn
  simp only [particles,dif_pos hn]
  exact hf.slice.datum.weak_master hn hb.folded hγ.1.le hγ.nonpos

end Continuation.PairLimit
end FengWangKac.Boltzmann
