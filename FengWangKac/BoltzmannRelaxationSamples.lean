import FengWangKac.BoltzmannRelaxationTimes

/-! # Densities selected along an energy tight sequence with Fisher control -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Relaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}
variable {x₀ y₀ x₁ y₁ x₂ y₂ X₀ Y₀ G₁ K₂ a₀ b₀ d₀' δ₀ : ℝ} {i₁ j₁ : ℕ}
variable {seq : ℕ → Velocity → ℝ} {times : ℕ → ℝ}

structure Samples (b : Angular) (γ : ℝ) (seq : ℕ → Velocity → ℝ) (g : Velocity → ℝ)
    (B M : ℝ) : Prop where
  slice : ∀ n, ∃ c C a A L, LogSlice (seq n) c C a A L
  conserved : ∀ n, SameMoments (seq n) g
  fisher : ∀ n, Expected volume (energyDensity (amplitude (seq n))) B
  third : ∀ n, moment 3 (seq n) ≤ M
  dissipation : ∀ n, Integrable (LongTime.dissipationDensity (seq n)) (full b γ).law
  vanishing : Tendsto (fun n => dissipationRate b γ (seq n)) atTop (𝓝 0)

theorem Samples.density (h : Samples b γ seq g B M) (n : ℕ) : PositiveDensity (seq n) := by
  obtain ⟨_,_,_,_,_,hs⟩ := h.slice n
  exact hs.density

theorem samples (hu : Regular b γ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hB : FisherBound u B) :
    ∃ times M, Tendsto times atTop atTop ∧
      Samples (unfolded b) γ (fun n => u (times n)) (equilibriumDensity (u 0)) B M := by
  obtain ⟨ts,M,ht⟩ := times_exist hu hb hγ (hB.cubic hu)
  have ht₀ (n) := zero_le_one.trans (ht.positive n)
  have he (n) : Integrable (LongTime.dissipationDensity (u (ts n))) (full (unfolded b) γ).law ∧
      dissipationRate (unfolded b) γ (u (ts n)) = dissipationRate b γ (u (ts n)) := by
    obtain ⟨_,_,_,_,_,hs⟩ := hu.slice (ht₀ n)
    exact unfolded_dissipation hs hb.folded hγ
  exact ⟨ts,M,ht.late,fun n => hu.slice (ht₀ n),
    fun n => LongTime.conserved hu hb.folded hγ _ (ht₀ n),fun n => hB _ (ht.positive n),
    ht.third,fun n => (he n).1,ht.vanishing.congr' (Eventually.of_forall fun n => (he n).2.symm)⟩

end Relaxation

end FengWangKac.Boltzmann
