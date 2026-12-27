import FengWangKac.BoltzmannStaticUniform
import FengWangKac.BoltzmannDensityKL

/-! # Symmetric witnesses on bounded energy sets with bounded total relative entropy -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Packets.Static
open JointEntropyPair Sharp Sharp.Rosenthal Sums Matching

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ l D c C a A L B K M R α r s t d δ ε : ℝ}
variable {f g : Velocity → ℝ} {μ : Measure Velocity} {H P Q : Set Velocity}
variable {V : Configuration n} {S U : Set (Configuration n)} {F G : Configuration n → ℝ}
variable {p : Pair} {E : Set Pair} {J : Pair → ℝ} {σ : Direction} {x : Attempt n}

open InformationTheory

structure Witness (b : Angular) (γ K : ℝ) (f : Velocity → ℝ) (F : Configuration n → ℝ) :
    Prop where
  particles : 2 ≤ n
  nonneg : ∀ V, 0 ≤ F V
  mass : (∫ V, F V) = 1
  symmetric : ExchangeableDensity F
  support : ∀ V, F V ≠ 0 → ∑ i, ‖V i‖^2 ≤ K*n
  entropy : EntropyPair F (tensorDensity f)
  total : klDiv (ParticleFisher.law F) (law (velocityLaw f) n) ≤ ENNReal.ofReal (log 4)
  finite : ∀ W, Family b γ W → ∀ k, FiniteProduction W F f k

theorem witness (hf : LogSlice f c C a A B)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ) (hr : 1 ≤ R) :
    Witness b γ (tailLevel C a) f (testDensity C a R f) := by
  have hn := size_two hr
  have h := tilt_law (separated_meas (R/2)) hf hn
  refine ⟨hn,density_nonneg hf.density h.pos,density_mass h.pos,
    density_symm _ _ _ _,?_,h.entropy,?_,fun W hw k => h.finite (hw.bounded hb hγ) k⟩
  · intro V hv
    have hs : V ∈ lowEnergy (tailLevel C a) (size R) := by
      by_contra hn'
      exact hv (density_out hn' _ _)
    change FengWangKac.energy V ≤ _ at hs
    rw [energy_eq_momentumEnergy,momentumEnergy] at hs
    exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hs
  obtain ⟨hk,he⟩ := particle_kl h.entropy
  rw [hf.density.tensor_law] at hk he
  have ht := ENNReal.ofReal_le_ofReal (he.trans_le (h.total hf.density))
  rw [ENNReal.ofReal_toReal hk] at ht
  exact ht

/-- Divergence with a common threshold over all cutoffs and choices of the
coordinate in the marginal term. -/
def Diverges (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (N : ℕ → ℕ)
    (F : ∀ j, Configuration (N j) → ℝ) : Prop :=
  ∀ B : ℝ, ∀ᶠ j in atTop, ∀ W, Family b γ W →
    ∀ k : Fin (N j), B ≤ (N j:ℝ) * production W (F j) f k

def Counterexample (b : Angular) (γ : ℝ) (f : Velocity → ℝ) : Prop :=
  ∃ K > 0, ∃ N : ℕ → ℕ, Tendsto N atTop atTop ∧
    ∃ F : ∀ j, Configuration (N j) → ℝ,
      (∀ j, Witness b γ K f (F j)) ∧ Diverges b γ f N F

end Packets.Static

end FengWangKac.Boltzmann
