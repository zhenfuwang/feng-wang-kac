import FengWangKac.BoltzmannAppendixCompletion
import FengWangKac.BoltzmannProfileOperator

/-! # Regularizing the angular measure without cutting off relative velocity -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ} {P : Velocity →L[ℝ] ℝ}

theorem tilt_folded (hb : b.Folded) (hν : 0 < ν₀) (he : 0 < ε) (θ : ℝ) :
    (tilted b θ hν he).Folded := by
  intro c hc
  exact hb c (fun hz => hc (by change b c * _ = 0; rw [hz,zero_mul]))

theorem tilt_below (b : Angular) (θ γ : ℝ) (hν : 0 < ν₀) (he : 0 < ε) (z : Event) :
    full (tilted b θ hν he) γ z ≤ full b γ z := by
  rw [full_tilted]
  exact mul_le_of_le_one_right ((full b γ).nonneg _) (grazingTilt_le he hν _ _)

theorem tilt_limit (b : Angular) (θ γ : ℝ) (hν : 0 < ν₀)
    {e : ℕ → ℝ} (he : ∀ n, 0 < e n) (hz : Tendsto e atTop (𝓝 0)) :
    RateLimit b γ (fun n => full (tilted b θ hν (he n)) γ) := by
  have ht : Tendsto e atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz,Eventually.of_forall he⟩
  refine ⟨fun n => tilt_below b θ γ hν (he n),fun z => ?_⟩
  simp only [full_tilted]
  simpa only [Function.comp_def,mul_one] using
    ((grazingTilt_limit ν₀ θ (arccos (cosine z.1 z.2))).comp ht).const_mul (full b γ z)

def stepSize (r : ℝ) (n : ℕ) := r * (1/((n:ℝ)+1))

theorem stepSize_range (hr : 0 < r) (n : ℕ) : stepSize r n ∈ Ioc 0 r :=
  ⟨by unfold stepSize; positivity,mul_le_of_le_one_right hr.le (one_div_le_one_div_of_le
    one_pos (le_add_of_nonneg_left (Nat.cast_nonneg n)) |>.trans_eq (one_div_one))⟩

theorem stepSize_limit (r : ℝ) : Tendsto (stepSize r) atTop (𝓝 0) := by
  simpa only [stepSize,mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul r

theorem initial_limit (hf : Datum f C a L) (hs : s ∈ Icc (0:ℝ) 1) (hr : 0 < r)
    (v : Velocity) : Tendsto (fun n => approximation f s (stepSize r n) v) atTop (𝓝 (f v)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht := (stepSize_limit r).mul_const (C+tailScale 1)
  rw [zero_mul] at ht
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n =>
    (Real.norm_eq_abs _).trans_le (approximation_uniform hf hs (stepSize_range hr n).1.le v)) ht

end Appendix

end FengWangKac.Boltzmann
