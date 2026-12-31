import FengWangKac.BoltzmannDissipativeKernel

/-! # Lifting the two-orientation comparison to the collision measure -/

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

def recoil (hij : i ≠ j) (g : Velocity → ℝ) (G : Configuration n → ℝ) (Y : Attempt n) :=
  tensorDensity g Y.1 * G Y.1 * (G ((particleReversal hij Y).1) - G Y.1)

def chargeTerm (hij : i ≠ j) (D₀ : Event → ℝ) (g : Velocity → ℝ)
    (G : Configuration n → ℝ) (Y : Attempt n) :=
  G Y.1 ^ 2 * (D₀ (event i j Y) * remaining g (separate hij Y.1).2)

theorem reversal_bound (hc : Charge g D₀) (hp : PositiveDensity g) (hij : i ≠ j)
    (G : Configuration n → ℝ) (Y : Attempt n) :
    2 * (recoil hij g G Y + recoil hij g G (particleReversal hij Y)) ≤
      chargeTerm hij D₀ g G Y + chargeTerm hij D₀ g G (particleReversal hij Y) := by
  have hr : 0 ≤ remaining g (separate hij Y.1).2 :=
    Finset.prod_nonneg fun _ _ => (hp.pos _).le
  have hh := mul_le_mul_of_nonneg_right
    (hc.inequality (event i j Y) (G Y.1) (G (nextState i j Y))) hr
  have h₁ : tensorDensity g Y.1 =
      incoming g (event i j Y) * remaining g (separate hij Y.1).2 := split_product hij _ g
  have h₂ : tensorDensity g (nextState i j Y) =
      incoming g (reversal (event i j Y)) * remaining g (separate hij Y.1).2 := by
    rw [nextState,split_product hij,extract_collide hij,separate_collide,incoming,before_reverse]
    rfl
  have h₃ : (separate hij (nextState i j Y)).2 = (separate hij Y.1).2 :=
    separate_collide hij _ _
  simp only [recoil,chargeTerm,particleReversal_twice,particleReversal_fst,event_reversal,h₁,h₂,h₃]
  linarith only [hh]

theorem pairing_bound (hij : i ≠ j) {A B : Attempt n → ℝ}
    (ha : Integrable A (W.particle hij).law) (hb : Integrable B (W.particle hij).law)
    (he : ∀ Y, 2 * (A Y + A (particleReversal hij Y)) ≤ B Y + B (particleReversal hij Y)) :
    2 * (∫ Y, A Y ∂(W.particle hij).law) ≤ ∫ Y, B Y ∂(W.particle hij).law := by
  have hm : MeasurePreserving (particleReversal hij) (W.particle hij).law
      (W.particle hij).law := (W.particle hij).balanced
  have ha' := hm.integrable_comp_of_integrable ha
  have hb' := hm.integrable_comp_of_integrable hb
  have hh := integral_mono ((ha.add ha').const_mul 2) (hb.add hb') he
  rw [integral_const_mul,integral_add' ha ha',integral_add' hb hb'] at hh
  simp only [Function.comp_apply,hm.integral_comp' A,hm.integral_comp' B] at hh
  linarith only [hh]

end Continuation.Fluctuation.Dissipative
end FengWangKac.Boltzmann
