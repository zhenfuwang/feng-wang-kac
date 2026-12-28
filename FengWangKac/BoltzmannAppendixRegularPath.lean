import FengWangKac.BoltzmannAppendixTranslation

/-! # Uniqueness of logarithmically controlled very soft solutions -/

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

theorem regular_derivative (hu : LogSolution b γ u T c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (v : Velocity) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r => u r v) (softQ b γ (u t) v) t := by
  have hc := Spread.collision_continuous hu hb hγ v
  have hi : IntervalIntegrable (fun s => softQ b γ (u s) v) volume 0 t :=
    (hc.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le
  have ho := hc.mono Ioo_subset_Icc_self
  have hd := intervalIntegral.integral_hasDerivAt_right hi
    (ho.stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (ho.continuousAt (isOpen_Ioo.mem_nhds ht))
  refine (hd.const_add (u 0 v)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
  exact hu.equation v r (Ioo_subset_Icc_self hr)

theorem regular_path (hu : LogSolution b γ u T c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) : Path b γ u T (secondPrice C a L 8) := by
  refine ⟨hu.time,fun t ht => slice_second (hu.slice t ht) 8,
    fun t ht v => ((hu.slice t ht).density.pos v).le,hu.continuous_time,fun v t ht => ?_⟩
  rw [collision_self b γ (hu.slice t (Ioo_subset_Icc_self ht)).density]
  exact regular_derivative hu hb hγ v ht

theorem regular_unique (hu : LogSolution b γ u T c C a A L)
    (hq : LogSolution b γ q T c' C' a' A' L') (hb : b.Folded) (hγ : VerySoft γ)
    (he : u 0 = q 0) (ht : t ∈ Icc 0 T) : u t = q t :=
  path_unique (regular_path hu hb hγ) (regular_path hq hb hγ) hb hγ he ht

theorem Path.distance (hu : Path b γ u T L) (hi : Integrable f) :
    ContinuousOn (fun r => velocityL1 (u r) f) (Icc 0 T) := by
  have hh := (tail_int (show 4 ≤ 8 by decide)).const_mul L
  refine continuousOn_of_dominated (F := fun t v => |u t v-f v|) ?_ ?_
    (hh.add hi.abs) ?_
  · exact fun t ht => ((hu.integrable ht).sub' hi).abs.aestronglyMeasurable
  · intro t ht
    filter_upwards with v
    rw [Real.norm_eq_abs,abs_abs,Pi.add_apply]
    exact (abs_sub _ _).trans (add_le_add ((hu.second _ ht).value v) le_rfl)
  exact ae_of_all _ fun v => ((hu.continuous v).sub continuousOn_const).abs

def Trace (u : ℝ → Velocity → ℝ) :=
  Tendsto (fun t => velocityL1 (u t) (u 0)) (𝓝[>] (0:ℝ)) (𝓝 0)

theorem Path.trace (hu : Path b γ u T L) (ht : 0 < T) : Trace u := by
  have h₀ := left_mem_Icc.mpr hu.time
  have hh := (hu.distance (hu.integrable h₀)) 0 h₀
  have he : velocityL1 (u 0) (u 0) = 0 := by simp [velocityL1]
  have hn : 𝓝[>] (0:ℝ) ≤ 𝓝[Icc 0 T] 0 :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (mem_of_superset (Ioc_mem_nhdsGT ht) Ioc_subset_Icc_self))
  unfold Trace
  simpa only [he] using (hh.tendsto.mono_left hn)

end Appendix

end FengWangKac.Boltzmann
