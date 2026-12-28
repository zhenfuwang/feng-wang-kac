import FengWangKac.BoltzmannRelaxationPositive

/-! # Positive continuous collision equilibria at every smoothing scale -/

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
variable {U₀ : Orthogonal} {κ : Velocity → ℝ} {φ₀ : ℕ → ℕ} {p₀ : Pair} {a₁ a₂ s₁ s₂ : ℝ}

structure Limit (seq : ℕ → Velocity → ℝ) (a : ℝ) (f : Velocity → ℝ) : Prop where
  continuous : Continuous f
  positive : ∀ v, 0 < f v
  equilibrium : Equilibrium f
  pointwise : ∀ v, Tendsto (fun n => blur a (seq n) v) atTop (𝓝 (f v))

theorem Samples.subseq (h : Samples b γ seq g B M) (hφ : StrictMono φ₀) :
    Samples b γ (seq ∘ φ₀) g B M :=
  ⟨fun n => h.slice (φ₀ n),fun n => h.conserved (φ₀ n),
    fun n => h.fisher (φ₀ n),fun n => h.third (φ₀ n),
    fun n => h.dissipation (φ₀ n),h.vanishing.comp hφ.tendsto_atTop⟩

theorem Samples.positive (h : Samples b γ seq g B M) (ha : 0 < a)
    (hl : ∀ v, Tendsto (fun n => blur a (seq n) v) atTop (𝓝 (f v))) (v : Velocity) :
    0 < f v := by
  have hm := (moment_nonneg (h.density 0) 3).trans (h.third 0)
  have hh : floor a (M+1) v ≤ (M+1)*f v := by
    apply ge_of_tendsto ((hl v).const_mul (M+1))
    filter_upwards with n
    obtain ⟨_,_,_,_,_,hf⟩ := h.slice n
    exact blur_lower hf ha (h.third n) v
  exact pos_of_mul_pos_right ((floor_pos ha _ _).trans_le hh) (by positivity)

theorem Samples.limit (h : Samples b γ seq g B M) (hb : MildKernel b γ) (hγ : VerySoft γ)
    (ha : 0 < a) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f, Limit (seq ∘ φ) a f := by
  obtain ⟨φ,hφ,f,hc,hl⟩ := compact h.density ha
  have hs := h.subseq hφ
  exact ⟨φ,hφ,f,hc,hs.positive ha hl,limit_equilibrium hs.density ha (hs.vanish hb hγ) hl,hl⟩

end Relaxation

end FengWangKac.Boltzmann
