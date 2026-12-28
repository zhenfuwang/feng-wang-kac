import FengWangKac.BoltzmannRelaxationSingular

/-! # Energy and singular cost integrated against the partner velocity -/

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

def weight (n : ℕ) (f : Velocity → ℝ) (v : Velocity) := bracket v ^ n * f v

def moment (n : ℕ) (f : Velocity → ℝ) := ∫ v, weight n f v

theorem weight_nonneg (hf : PositiveDensity f) (n : ℕ) (v : Velocity) :
    0 ≤ weight n f v := mul_nonneg (pow_nonneg (bracket_pos _).le _) (hf.pos _).le

theorem moment_nonneg (hf : PositiveDensity f) (n : ℕ) :
    0 ≤ moment n f := integral_nonneg (weight_nonneg hf n)

theorem weight_int (hf : LogSlice f c C a A L) (hn : 0 < n) : Integrable (weight n f) :=
  moment_int hf.density hf.bounds hn

theorem energy (hf : LogSlice f c C a A L) :
    moment 2 f = 1 + ∫ v, ‖v‖^2 * f v := by
  simp only [moment,weight,bracket_sq,add_mul,one_mul]
  rw [integral_add hf.density.integrable (energy_int hf.density hf.bounds),hf.density.mass]

theorem energy_conserved (hf : LogSlice f c C a A L) (hg : LogSlice g c' C' a' A' L')
    (h : SameMoments f g) : moment 2 f = moment 2 g := by
  rw [energy hf,energy hg,h.energy]

def partnerCost (γ : ℝ) (f : Velocity → ℝ) (v w : Velocity) :=
  weight 2 f w + (speed (v,w) ^ (γ+2)) ^ 2 * f w

theorem partner_mean (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hB : Expected volume (fun w => f w^3) B) (v : Velocity) :
    Expected volume (partnerCost γ f v) (moment 2 f + radialCost γ B) := by
  have h : Expected volume (weight 2 f) (moment 2 f) := ⟨weight_int hf (by decide),le_rfl⟩
  exact h.add (singular_mean hf.density hf.continuous.measurable hγ hB v)

end Relaxation

end FengWangKac.Boltzmann
