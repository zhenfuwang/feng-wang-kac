import FengWangKac.BoltzmannLongFixed

/-! # Passage of equilibrium entropy monotonicity from particles to the continuum -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace LongTime
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}

theorem stationary_mono (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ)
    (hg : Stationary g d M l D) (hn : 2 ≤ n) :
    AntitoneOn (stationaryAt (particles hf hb hγ) g n) (Ici 0) := by
  intro s hs t _ hst
  simp only [stationaryAt,particles,dif_pos hn]
  exact contraction hf hn hb hγ.nonpos hg hs hst

theorem entropy_mono (hu : Regular b γ u) (hb : PowerAngles b β ν₀ θ l D)
    (hγ : VerySoft γ) (hg : Stationary g d M a' A') :
    AntitoneOn (fun t => velocityEntropy (u t) g) (Ici 0) := by
  obtain ⟨_,_,_,_,_,hf⟩ := hu.slice (le_refl 0)
  intro s hs t ht hst
  refine le_of_tendsto_of_tendsto (stationary_fixed hu hf hb hγ hg ht)
    (stationary_fixed hu hf hb hγ hg hs) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact stationary_mono hf hb.folded hγ hg hn hs ht hst

theorem entropy_nonneg (hu : Regular b γ u) (hb : PowerAngles b β ν₀ θ l D)
    (hγ : VerySoft γ) (hg : Stationary g d M a' A') (ht : 0 ≤ t) :
    0 ≤ velocityEntropy (u t) g := by
  obtain ⟨_,_,_,_,_,hf⟩ := hu.slice (le_refl 0)
  refine ge_of_tendsto (stationary_fixed hu hf hb hγ hg ht) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (hg.finite hf hb.folded hγ hn ht).entropy_nonneg

theorem entropy_limit (hu : Regular b γ u) (hb : PowerAngles b β ν₀ θ l D)
    (hγ : VerySoft γ) (hg : Stationary g d M a' A') {times : ℕ → ℝ}
    (ht : Tendsto times atTop atTop)
    (he : Tendsto (fun j => velocityEntropy (u (times j)) g) atTop (𝓝 0)) :
    Tendsto (fun t => velocityEntropy (u t) g) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun y hy => ?_,fun y hy => ?_⟩
  · filter_upwards [eventually_ge_atTop 0] with t ht'
    exact hy.trans_le (entropy_nonneg hu hb hγ hg ht')
  obtain ⟨i,hi,hi'⟩ := ((ht.eventually (eventually_ge_atTop 0)).and
    (he.eventually (gt_mem_nhds hy))).exists
  filter_upwards [eventually_ge_atTop (times i)] with t hti
  exact lt_of_le_of_lt (entropy_mono hu hb hγ hg hi (hi.trans hti) hti) hi'

end LongTime

end FengWangKac.Boltzmann
