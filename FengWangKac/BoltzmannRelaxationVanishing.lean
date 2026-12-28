import FengWangKac.BoltzmannRelaxationAverage

/-! # Removing both kernel weights from a sequence with vanishing entropy production -/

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

theorem defect_nonneg (f : Velocity → ℝ) : 0 ≤ defect f :=
  integral_nonneg (fun _ => abs_nonneg _)

theorem Samples.vanish (hs : Samples b γ seq g B M) (hb : MildKernel b γ)
    (hγ : VerySoft γ) :
    Tendsto (fun j => defect (seq j)) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ ha => Eventually.of_forall fun _ => ha.trans_le (defect_nonneg _),
    fun a ha => ?_⟩
  have h := ((missing_limit hb).add
    ((stepSize_limit 1).mul_const (surface.real univ * (18*M)))).const_mul 2
  rw [zero_mul,add_zero,mul_zero] at h
  obtain ⟨n,hn⟩ := (h.eventually (gt_mem_nhds ha)).exists
  let ε := stepSize 1 n
  have hε : 0 < ε := (stepSize_range zero_lt_one n).1
  let K := 2*(missing b n + ε*(surface.real univ * (18*M)))
  have hk : K < a := hn
  have he := ((hs.vanishing.const_mul 4).const_mul (n/ε)).const_add K
  rw [mul_zero,mul_zero,add_zero] at he
  filter_upwards [he.eventually (gt_mem_nhds hk)] with j hj
  obtain ⟨_,_,_,_,_,hf⟩ := hs.slice j
  exact (small_defect hf (hs.third j) (hs.dissipation j) hγ n hε).trans_lt hj

end Relaxation

end FengWangKac.Boltzmann
