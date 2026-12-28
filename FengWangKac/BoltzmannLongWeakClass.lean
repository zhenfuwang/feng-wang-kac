import FengWangKac.BoltzmannLongUnfoldedFlow

/-! # Velocity moments and weak entropy solutions in the time-averaged convergence theorem -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace LongTime
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}

structure EntropyFlow (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) : Prop where
  measurable : ∀ T, 0 ≤ T → Measurable (Function.uncurry (freeze u T))
  density : ∀ t, 0 ≤ t → PositiveDensity (u t)
  conserved : Conserved u (u 0)
  energy : ∀ t, 0 ≤ t → Integrable (fun v => ‖v‖^2*u t v)
  entropy : ∀ t, 0 ≤ t → Integrable (fun v => log (u t v)*u t v)
  absolute : ∃ M, ∀ t, 0 ≤ t → logMass (u t) ≤ M
  finite : ∀ t, 0 ≤ t → Integrable (dissipationDensity (u t)) (full b γ).law
  balance : ∀ t, 0 ≤ t → IntervalIntegrable (fun r => dissipationRate b γ (u r)) volume 0 t ∧
    boltzmannEntropy (u t) + (∫ r in (0:ℝ)..t, dissipationRate b γ (u r)) =
      boltzmannEntropy (u 0)
  signed : ∀ t, 0 ≤ t → ∀ ψ B, ContDiff ℝ 2 ψ → Curvature ψ B →
    Integrable (signedChange (u t) ψ) (full b γ).law ∧
    IntervalIntegrable (fun r => signedRate b γ (u r) ψ) volume 0 t ∧
    (∫ v, ψ v*u t v) - (∫ v, ψ v*u 0 v) = ∫ r in (0:ℝ)..t, signedRate b γ (u r) ψ
  angular : ∀ t, 0 ≤ t → ∀ ψ B, ContDiff ℝ 2 ψ → Curvature ψ B →
    Packets.WeakTest (fun r => velocityLaw (u r)) t (Packets.variation b γ ψ) ψ

theorem entropy_flow (hu : Regular b γ u) (hb : b.Folded) (hγ : VerySoft γ) :
    EntropyFlow (unfolded b) γ u := by
  refine ⟨?_,fun _ ht => hu.density ht,?_,?_,?_,uniform_logMass hu hb hγ,?_,?_,?_,?_⟩
  · intro T hT
    obtain ⟨_,_,_,_,_,h⟩ := hu T hT
    exact h.curve.measurable
  · intro t ht
    obtain ⟨_,_,_,_,_,h⟩ := hu t ht
    exact moments h hb hγ (right_mem_Icc.mpr ht)
  · intro t ht
    obtain ⟨_,_,_,_,_,h⟩ := hu.slice ht
    exact energy_int h.density h.bounds
  · intro t ht
    obtain ⟨_,_,_,_,_,h⟩ := hu.slice ht
    exact entropy_integrable h
  · intro t ht
    obtain ⟨_,_,_,_,_,h⟩ := hu.slice ht
    exact (unfolded_dissipation h hb hγ).1
  · intro t ht
    obtain ⟨_,_,_,_,_,h⟩ := hu t ht
    exact unfolded_balance h hb hγ (right_mem_Icc.mpr ht)
  · intro t ht ψ B hd hB
    obtain ⟨_,_,_,_,_,h⟩ := hu t ht
    have hi := right_mem_Icc.mpr ht
    exact ⟨(signed_formula (h.slice t hi) hb hγ hd hB).1,signed_time h hb hγ hi hd hB⟩
  intro t ht ψ B hd hB
  obtain ⟨_,_,_,_,_,h⟩ := hu t ht
  exact unfolded_weak h hb hγ (right_mem_Icc.mpr ht) hd hB

theorem sixth_moment (hu : Regular b γ u) (hγ : VerySoft γ) :
    2+|γ| < (6:ℝ) ∧ Integrable (fun v => bracket v^6 * u 0 v) := by
  obtain ⟨_,_,_,_,_,hf⟩ := hu.slice le_rfl
  exact ⟨by rw [abs_of_nonpos hγ.nonpos]; linarith [hγ.1],
    moment_int hf.density hf.bounds (by decide)⟩

end LongTime

end FengWangKac.Boltzmann
