import FengWangKac.BoltzmannLargeTimeCompare
import FengWangKac.BoltzmannHSLxgDeviation

/-! # Joint entropic chaos at large times in the very soft regime -/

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
open Viscosity Partial Partial.Smoothing Terminal Appendix
variable {P : Scheme b γ f} {r₀ : ℕ}

theorem sampling (hf : LogSlice f c C a A L) (hδ : 0 < δ) : Sampling f δ := by
  intro M ε hε
  obtain ⟨m,_,he⟩ := unrevealed_deviation hf hδ hε M
  refine ⟨max 2 m,le_max_left _ _,?_⟩
  intro n F C' a' hl hm r hr ι
  exact he n r ((le_max_right ..).trans hr) F C' a' hl hm.standard ι

theorem equilibrium (hf : LogSlice f c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) :
    TailSmall (stationaryAt (particles hf hb.folded hγ) (equilibriumDensity f)) :=
  equilibrium_of_sampling hf hb hν hγ hg hd (sampling hf (gain_pos hγ))

/-- The particle threshold and time threshold can be chosen independently.
There is no restriction on the relative growth of the two variables. -/
structure JointRelaxation (f : Velocity → ℝ) (Z : ∀ n, ℝ → State n)
    (u : ℝ → Velocity → ℝ) : Prop where
  stationary : TailSmall (stationaryAt Z (equilibriumDensity f))
  finite : ∀ n, 2 ≤ n → ∀ t, 0 ≤ t → EntropyPair (Z n t) (tensorDensity (u t))
  entropy : TailSmall (entropyAt Z u)
  marginal : ∀ r, 0 < r → TailSmall (marginalDistance Z u r)

theorem joint (hP : P.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) (hc : γ + ν₀ ≤ -2) :
    JointRelaxation f (particles hf.slice hb.folded hγ) u := by
  have he := equilibrium hf.slice hb (by linarith [hγ.1]) hγ hg hd
  have ht := transfer_late hP hf hb hγ he
  refine ⟨he,?_,ht,fun _ hj => marginal_late hP hf hb hγ ht hj⟩
  intro n hn t hs
  exact tensor_pair_congr (CompactChaos.finite hP hf hb.folded hγ hn hs) (version_eq hP hs)

end Late
end FengWangKac.Boltzmann
