import FengWangKac.BoltzmannAppendixRegularPath

/-! # Weakening spatial regularity at the initial time in the uniqueness argument -/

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

open Decay

/-- No uniform estimate on derivatives near time zero is imposed. -/
structure Interior (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) (T : ℝ) : Prop where
  trace : Trace u
  paths : ∀ s t, 0 < s → s ≤ t → t ≤ T → ∃ L, Path b γ (translateTime u s) (t-s) L

theorem l1_triangle (hf : Integrable f) (hg : Integrable g) (hh : Integrable h) :
    velocityL1 f g ≤ velocityL1 f h + velocityL1 g h := by
  unfold velocityL1
  rw [← integral_add (hf.sub' hh).abs (hg.sub' hh).abs]
  refine integral_mono (hf.sub' hg).abs ((hf.sub' hh).abs.add'' (hg.sub' hh).abs) (fun v => ?_)
  exact (show |f v-g v| = |(f v-h v)-(g v-h v)| by ring_nf).trans_le (abs_sub _ _)

theorem interior_unique (hu : Interior b γ u T) (hq : Path b γ q T M)
    (hb : b.Folded) (hγ : VerySoft γ) (he : u 0 = q 0) (ht : t ∈ Icc 0 T) : u t = q t := by
  rcases ht.1.eq_or_lt with hz|hp
  · rwa [← hz]
  obtain ⟨_,hv⟩ := hu.paths t t hp le_rfl ht.2
  have hf := hv.second 0 (left_mem_Icc.mpr hv.time)
  simp only [translateTime,add_zero] at hf
  refine equal_of_distance hf.continuous (hq.second _ ht).continuous (hf.integrable (by decide))
    (hq.integrable ht) ?_
  have htr := hu.trace
  unfold Trace at htr
  rw [he] at htr
  have hq₀ := hq.trace (hp.trans_le ht.2)
  unfold Trace at hq₀
  have he' : Tendsto (fun s => exp (mixedPrice b γ M * (t-s))) (𝓝[>] (0:ℝ))
      (𝓝 (exp (mixedPrice b γ M * (t-0)))) :=
    (show Continuous (fun s => exp (mixedPrice b γ M*(t-s))) by fun_prop).continuousWithinAt
  have ht' := (htr.add hq₀).mul he'
  rw [add_zero,zero_mul] at ht'
  apply ge_of_tendsto ht'
  filter_upwards [Ioc_mem_nhdsGT hp] with s hs
  obtain ⟨_,h⟩ := hu.paths s t hs.1 hs.2 ht.2
  have hi := h.integrable (left_mem_Icc.mpr h.time)
  simp only [translateTime,add_zero] at hi
  have hj := hq.integrable (show s ∈ Icc 0 T from ⟨hs.1.le,hs.2.trans ht.2⟩)
  have hn := hq.integrable (left_mem_Icc.mpr hq.time)
  exact (shifted_comparison h hq hb hγ hs.1.le hs.2 ht.2).trans
    (mul_le_mul_of_nonneg_right (l1_triangle hi hj hn) (exp_pos _).le)

theorem compare_regular (hu : Interior b γ u T) (hq : LogSolution b γ q T c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ) (he : u 0 = q 0) (ht : t ∈ Icc 0 T) : u t = q t :=
  interior_unique hu (regular_path hq hb hγ) hb hγ he ht

end Appendix

end FengWangKac.Boltzmann
