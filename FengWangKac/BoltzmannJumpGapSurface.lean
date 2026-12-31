import FengWangKac.BoltzmannJumpGapBudget

/-! # Unweighted surface discrepancy and symmetry of the outgoing pair -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Late
open Continuation Continuation.PairLimit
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

def surfaceRate : Rate := ⟨fun _ => 1,measurable_const,fun _ => zero_le_one,
  fun _ => rfl,fun _ => rfl⟩

theorem surfaceBound : surfaceRate.pair.Bounded (surface.real univ) := by
  refine ⟨measureReal_nonneg,fun _ => integrable_const 1,fun p => ?_⟩
  change (∫ _ : Direction, (1:ℝ) ∂surface) ≤ _
  simp

def stepGap (i j : Fin n) (F : Configuration n → ℝ) (x : Attempt n) :=
  |F (nextState i j x) - F x.1|

def work (W : Rate) (i j : Fin n) (F : Configuration n → ℝ) (x : Attempt n) :=
  W (event i j x) * stepGap i j F x

theorem work_int (hw : W.pair.Bounded K) (h : i ≠ j) (hi : Integrable F) :
    Integrable (work W i j F) (volume.prod surface) := by
  have hu := (W.particle h).law_integrable.mp ((Rate.bounded_particle h hw).move hi).abs
  simp only [Jump.move,Rate.particle_target] at hu
  exact hu

theorem integral_work (W : Rate) (h : i ≠ j) (F : Configuration n → ℝ) :
    (∫ x, work W i j F x ∂volume.prod surface) = swing W h F := by
  rw [swing,Jump.law_integral]
  simp only [Jump.move,Rate.particle_target]
  rfl

theorem unweighted (h : i ≠ j) (F : Configuration n → ℝ) :
    swing surfaceRate h F = ∫ x, stepGap i j F x ∂volume.prod surface := by
  rw [← integral_work]
  simp [work,surfaceRate]

def switchOut (x : Attempt n) : Attempt n := (x.1,-x.2)

theorem switch_preserving : MeasurePreserving (switchOut (n := n))
    (volume.prod surface) (volume.prod surface) :=
  (MeasurePreserving.id volume).prod antipodal

theorem next_switch (h : i ≠ j) (x : Attempt n) :
    nextState i j (switchOut x) = nextState i j x ∘ Equiv.swap i j := by
  simp only [nextState,switchOut,collide,if_neg h,outgoing_flip]
  funext k
  by_cases hj : k = j
  · subst k; simp [replacePair,Ne.symm h]
  by_cases hi : k = i
  · subst k; simp [replacePair,Ne.symm h]
  simp [replacePair,Equiv.swap_apply_of_ne_of_ne hi hj,hi,hj]

theorem gap_switch (h : i ≠ j) (hs : ExchangeableDensity F) :
    ∀ᵐ x ∂(volume.prod surface), stepGap i j F (switchOut x) = stepGap i j F x := by
  have hu := (surfaceRate.particle h).ae_target (hs (Equiv.swap i j))
  have he : (surfaceRate.particle h).law = volume.prod surface := by
    change (volume.prod surface).withDensity (fun _ => ENNReal.ofReal 1) = _
    simp
  rw [he] at hu
  filter_upwards [hu] with x hx
  rw [stepGap,stepGap,next_switch h]
  rw [Rate.particle_target] at hx
  exact congrArg (fun v => |v - F x.1|) hx

end Late
end FengWangKac.Boltzmann
