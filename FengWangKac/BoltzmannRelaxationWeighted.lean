import FengWangKac.BoltzmannRelaxationTail

/-! # Convergence in the energy-weighted and unweighted L1 norms -/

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

theorem Tight.estimate (h : Tight seq f C K) (hε : 0 < ε) (n : ℕ) :
    (∫ v, distance (seq n) f v) ≤
    (∫ v, window ε v * |seq n v - f v|) + ε * (K+K) := by
  have hi := (h.third n).integrable
  have hj := h.expected.integrable
  have hk := h.window_int hε n
  refine (integral_mono (h.integrable n) (hk.add ((hi.add hj).const_mul ε))
    (fun v => tail_bound (h.nonneg n v) (h.pos v) hε.le)).trans ?_
  refine (integral_add hk ((hi.add hj).const_mul ε)).trans_le ?_
  rw [integral_const_mul,integral_add' hi hj]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add (h.third n).le h.expected.le) hε.le)

theorem Tight.weighted (h : Tight seq f C K) :
    Tendsto (fun n => ∫ v, distance (seq n) f v) atTop (𝓝 0) := by
  have hn (n : ℕ) : 0 ≤ ∫ v, distance (seq n) f v :=
    integral_nonneg (fun v => mul_nonneg (linearEnergy_pos v).le (abs_nonneg _))
  refine tendsto_order.2 ⟨fun _ ha => Eventually.of_forall fun n => ha.trans_le (hn n),
    fun a ha => ?_⟩
  have hh := (stepSize_limit 1).mul_const (K+K)
  rw [zero_mul] at hh
  obtain ⟨j,hj⟩ := (hh.eventually (gt_mem_nhds ha)).exists
  have he := (stepSize_range zero_lt_one j).1
  have hl := (h.window_limit he).add_const (stepSize 1 j*(K+K))
  rw [zero_add] at hl
  exact (hl.eventually (gt_mem_nhds hj)).mono fun n hn' => (h.estimate he n).trans_lt hn'

theorem Tight.l1 (h : Tight seq f C K) :
    Tendsto (fun n => velocityL1 (seq n) f) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => velocityL1_nonneg _ _) (fun n => ?_) h.weighted
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (h.integrable n)
    (ae_of_all _ fun v => ?_)
  exact le_mul_of_one_le_left (abs_nonneg _) (linearEnergy_one v)

end Relaxation

end FengWangKac.Boltzmann
