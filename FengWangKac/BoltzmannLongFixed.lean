import FengWangKac.BoltzmannLongCompact

/-! # The particle entropy relative to equilibrium at a fixed positive or zero time -/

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

def stationaryAt (Z : ∀ n, ℝ → State n) (g : Velocity → ℝ) (n : ℕ) (t : ℝ) :=
  normalizedEntropy (Z n t) (tensorDensity g)

theorem law (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ)
    (hn : 2 ≤ n) (ht : 0 ≤ t) : ParticleLaw f C a (particles hf hb hγ n t) := by
  rw [particles,dif_pos hn]
  exact hf.datum.law hn hb hγ.nonpos ht

theorem finite (hu : Regular b γ u) (hf : LogSlice (u 0) c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ) (hn : 2 ≤ n) (ht : 0 ≤ t) :
    EntropyPair (particles hf hb hγ n t) (tensorDensity (u t)) := by
  obtain ⟨_,_,_,_,_,h⟩ := hu.slice ht
  exact (law hf hb hγ hn ht).entropy_reference hf.bounds.upper_pos
    hf.bounds.decay h.density h.bounds

theorem Stationary.finite (hg : Stationary g d M l D) (hf : LogSlice f c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ) (hn : 2 ≤ n) (ht : 0 ≤ t) :
    EntropyPair (particles hf hb hγ n t) (tensorDensity g) :=
  (law hf hb hγ hn ht).entropy_reference hf.bounds.upper_pos
    hf.bounds.decay hg.density hg.bounds

theorem fixed (hu : Regular b γ u) (hf : LogSlice (u 0) c C a A L)
    (hb : PowerAngles b β ν₀ θ l D) (hγ : VerySoft γ) (ht : 0 ≤ t) :
    Tendsto (fun n => entropyAt (particles hf hb.folded hγ) u n t) atTop (𝓝 0) := by
  obtain ⟨K,_,he⟩ := compact_rate hu hf hb hγ ht
  have hz := right_mem_Icc.mpr ht
  refine squeeze_zero' ?_ ?_ (log_vanish K)
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact ((he n hn).finite t hz).entropy_nonneg
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (he n hn).pointwise t hz

theorem stationary_fixed (hu : Regular b γ u) (hf : LogSlice (u 0) c C a A L)
    (hb : PowerAngles b β ν₀ θ l D) (hγ : VerySoft γ) (hg : Stationary g d M a' A')
    (ht : 0 ≤ t) :
    Tendsto (fun n => stationaryAt (particles hf hb.folded hγ) g n t) atTop
      (𝓝 (velocityEntropy (u t) g)) := by
  let Z := particles hf hb.folded hγ
  have hh := fixed hu hf hb hγ ht
  obtain ⟨_,_,_,_,_,h⟩ := hu.slice ht
  obtain ⟨K,_,hk⟩ := fixed_error h.density hg.density h.datum (floor_of_bounds hg.bounds)
  have he : Tendsto (fun n => stationaryAt Z g n t - entropyAt Z u n t -
      velocityEntropy (u t) g) atTop (𝓝 0) := by
    have ht' := hh.sqrt.const_mul K
    rw [sqrt_zero,mul_zero] at ht'
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ ht'
    filter_upwards [eventually_ge_atTop 2,hh.eventually (Iic_mem_nhds zero_lt_one)] with n hn hn'
    exact hk (n := n) (by omega) _ (finite hu hf hb.folded hγ hn ht)
      (hg.finite hf hb.folded hγ hn ht) hn'
  have hx := (he.add_const (velocityEntropy (u t) g)).add hh
  simpa only [Z,sub_add_cancel,zero_add,add_zero] using hx

end LongTime

end FengWangKac.Boltzmann
