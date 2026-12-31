import FengWangKac.BoltzmannTerminalBefore

/-! # Uniform propagation of chaos up to and including the end of the strong lifespan -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Terminal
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

/-- This conclusion includes every marginal entropy and the corresponding
total variation estimate on the closed time interval. -/
structure ClosedChaos (Z : ∀ n, ℝ → State n) (u : ℝ → Velocity → ℝ) (T : ℝ) : Prop where
  bounded : ∀ n, 2 ≤ n → ∃ R, FiniteRate (Z n) u T R
  small : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, FiniteRate (Z n) u T ε

theorem closed (hP : P.Limit φ u) (hf : LogSlice f c C a A L)
    (hb : PowerAngles b β ν₀ θ l D) (hγ : VerySoft γ)
    (hT : 0 < T) (hs : ∀ s ∈ Ioo 0 T, Solvable b γ f s) :
    ClosedChaos (particles hf hb.folded hγ) (version P φ) T := by
  let Z := particles hf hb.folded hγ
  let w := version P φ
  have h (ε : ℝ) (hε : 0 < ε) : ∃ U : ℕ → ℝ, (∀ n, 2 ≤ n → FiniteRate (Z n) w T (U n)) ∧
      ∀ᶠ n in atTop, U n < ε := by
    obtain ⟨s,hs',a',m,L',g,R,hg,hr,hh⟩ := at_end hP hf hb.folded hγ hT hε
    obtain ⟨K,_,hk⟩ := finite_before hP hf hb hγ (hs s hs')
    let J := fun n : ℕ => K*(1+log (n:ℝ))^4/n
    let H := fun n : ℕ => 2 * stationaryAt Z g n s + R
    refine ⟨fun n => max (J n) (H n),?_,?_⟩
    · intro n hn
      refine finite_rate hT.le (fun t ht => (law hf hb.folded hγ hn ht.1).symmetric)
        (fun t ht => version_density hP ht.1) (fun t ht => ?_)
      rcases le_total t s with hts|hst
      · exact ⟨(hk n hn).finite t ⟨ht.1,hts⟩,
          ((hk n hn).pointwise t ⟨ht.1,hts⟩).trans (le_max_left _ _)⟩
      obtain ⟨hi,he⟩ := hh n hn t ⟨hst,ht.2⟩
      exact ⟨hi,he.trans (le_max_right _ _)⟩
    have ht := ((before hP hf hb hγ (hs s hs') hg).const_mul 2).add_const R
    filter_upwards [(log_vanish K).eventually (gt_mem_nhds hε),
      ht.eventually (gt_mem_nhds hr)] with n hn hn'
    exact max_lt hn hn'
  refine ⟨?_,?_⟩
  · obtain ⟨U,hu,_⟩ := h 1 one_pos
    exact fun n hn => ⟨U n,hu n hn⟩
  intro ε hε
  obtain ⟨U,hu,hu'⟩ := h ε hε
  filter_upwards [eventually_ge_atTop 2,hu'] with n hn hn'
  exact finite_rate hT.le (fun t ht => (law hf hb.folded hγ hn ht.1).symmetric)
    (fun t ht => version_density hP ht.1)
    (fun t ht => ⟨(hu n hn).finite t ht,((hu n hn).pointwise t ht).trans hn'.le⟩)

theorem through_first_loss (hP : P.Limit φ u) (hf : LogSlice f c C a A L)
    (hb : PowerAngles b β ν₀ θ l D) (hγ : VerySoft γ) (he : FiniteLife b γ f T) :
    ClosedChaos (particles hf hb.folded hγ) (version P φ) T :=
  closed hP hf hb hγ he.1 fun s hs => (he.2 s hs.1).mpr hs.2

end Continuation.Terminal
end FengWangKac.Boltzmann
