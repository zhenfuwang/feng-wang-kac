import FengWangKac.BoltzmannFisherMonotone
import FengWangKac.BoltzmannLongClassicalRates

/-! # Uniform entropic chaos under the angular criterion without a monotonicity assumption -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Fisher
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport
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

theorem global (hu : GlobalClassical b γ u) (hf : Datum (u 0) C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) :
    AntitoneOn (fun t => information (u t)) (Ici 0) := by
  intro s hs t ht hst
  have ht' := mem_Ici.mp ht
  have hp : 0 < t + 1 := by positivity
  obtain ⟨_,_,_,_,hq⟩ := hu.estimates hf hb hγ hp.le
  exact antitone (hu _ hp).1 hq hf hb hγ hg hd ⟨hs,hst.trans_lt (lt_add_one _)⟩
    ⟨ht,lt_add_one _⟩ hst

theorem monotone (hu : GlobalClassical b γ u) (hf : Datum (u 0) C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) :
    FisherMonotone u := by
  intro s hs t ht hst
  have hm := global hu hf hb hγ hg hd
  have hs' : 0 ≤ s := zero_le_one.trans (mem_Ici.mp hs)
  have hh := hm hs' (hs'.trans hst) hst
  unfold information at hh
  exact le_of_mul_le_mul_left hh (by norm_num : (0:ℝ) < 4)

theorem uniform (hu : GlobalClassical b γ u) (hf : Datum (u 0) C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) (ha : AveragingTheorem) :
    let Z := particles hf.slice hb.folded hγ
    GlobalRates b γ u C a Z ∧ Relaxes u (equilibriumDensity (u 0)) ∧
      UniformFloor u ∧ UniformChaos Z u :=
  hu.uniform hf hb hγ (monotone hu hf hb hγ hg hd) ha

end Fisher

end FengWangKac.Boltzmann
