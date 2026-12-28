import FengWangKac.BoltzmannRelaxationRecovery
import FengWangKac.BoltzmannLongTheorem

/-! # Relaxation in relative entropy and L1 with no external averaging hypothesis -/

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

/-- A uniform Fisher bound on the time interval [1,∞) suffices. -/
theorem relaxation (hu : Regular b γ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hB : FisherBound u B) :
    Relaxes u (equilibriumDensity (u 0)) := by
  obtain ⟨ts,M,ht,hs⟩ := samples hu hb hγ hB
  obtain ⟨_,_,_,_,_,hf⟩ := hu.slice le_rfl
  have hτ := heat_pos hf
  exact sequence_relaxation hu hb hγ hτ (LongTime.conserved hu hb.folded hγ)
    (hB.cubic hu) ht (hs.converge (mild_kernel hb hγ) hγ hτ)

theorem average_limit (hc : ∀ T, 0 ≤ T → ContinuousOn H (Icc 0 T))
    (hp : ∀ t, 0 ≤ H t) (hl : Tendsto H atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => (∫ t in (0:ℝ)..T, H t) / T) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun x hx => ?_,fun ε hε => ?_⟩
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with T ht
    exact hx.trans_le (div_nonneg (intervalIntegral.integral_nonneg ht (fun t _ => hp t)) ht)
  obtain ⟨R,hr⟩ := eventually_atTop.1
    ((eventually_ge_atTop (0:ℝ)).and (hl.eventually (gt_mem_nhds (half_pos hε))))
  have hR := (hr R le_rfl).1
  have h (t) (ht : R ≤ t) : H t < ε/2 := (hr t ht).2
  have h₁ : IntervalIntegrable H volume 0 R := (hc R hR).intervalIntegrable_of_Icc hR
  have ht₀ : Tendsto (fun T : ℝ => (∫ t in (0:ℝ)..R, H t) / T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_gt_atTop R,ht₀.eventually (gt_mem_nhds (half_pos hε))] with T ht hi
  have hT := hR.trans_lt ht
  have h₂ : IntervalIntegrable H volume R T :=
    ((hc T hT.le).mono (Icc_subset_Icc hR le_rfl)).intervalIntegrable_of_Icc ht.le
  have hb := intervalIntegral.integral_mono_on ht.le h₂
    (intervalIntegrable_const (c := ε/2)) (fun t h' => (h t h'.1).le)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hb
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂,div_lt_iff₀ hT]
  linarith only [hb,(div_lt_iff₀ hT).mp hi,mul_nonneg hR hε.le]

theorem averaged (hu : Regular b γ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hB : FisherBound u B) :
    Averaged u (equilibriumDensity (u 0)) := by
  obtain ⟨_,_,_,_,_,hf⟩ := hu.slice le_rfl
  exact average_limit (fun _ ht => continuous_distance hu (thermal_density (heat_pos hf) _) ht)
    (fun _ => velocityL1_nonneg _ _) (relaxation hu hb hγ hB).2

end Relaxation

end FengWangKac.Boltzmann
