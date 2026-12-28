import FengWangKac.BoltzmannLongSplit
import FengWangKac.RenyiEquilibrium

/-! # Transferring entropy relaxation to the entire time axis -/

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

def UniformFloor (u : ℝ → Velocity → ℝ) :=
  ∃ c A, ∀ t, 0 ≤ t → Floor (u t) c A

def Relaxes (u : ℝ → Velocity → ℝ) (g : Velocity → ℝ) :=
  Tendsto (fun t => velocityEntropy (u t) g) atTop (𝓝 0) ∧
  Tendsto (fun t => velocityL1 (u t) g) atTop (𝓝 0)

theorem pinsker (hf : LogSlice f c C a A L) (hg : Stationary g d M l D) :
    velocityL1 f g ≤ √(2 * velocityEntropy f g) := by
  have h := hf.bounds
  have h' := hg.bounds
  have hL : 0 < max (max C A) (max M D) := lt_max_of_lt_left (lt_max_of_lt_left h.upper_pos)
  exact velocity_pinsker
    (lt_min (lt_min h.lower_pos h.decay) (lt_min h'.lower_pos h'.decay)) hL
    (h.profile hf.density
      ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _))
      ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _)))
    (h'.profile hg.density
      ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
      ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _)))

theorem relaxes (hu : Regular b γ u) (hg : Stationary g d M l D)
    (he : Tendsto (fun t => velocityEntropy (u t) g) atTop (𝓝 0)) : Relaxes u g := by
  have hv := (he.const_mul 2).sqrt
  rw [mul_zero,sqrt_zero] at hv
  refine ⟨he,squeeze_zero' (Eventually.of_forall fun _ => velocityL1_nonneg _ _) ?_ hv⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  obtain ⟨_,_,_,_,_,h⟩ := hu.slice ht
  exact pinsker h hg

theorem uniform (hu : Regular b γ u) (hf : LogSlice (u 0) c C a A L)
    (hb : PowerAngles b β ν₀ θ l D) (hγ : VerySoft γ) (hg : Stationary g d M a' A')
    (hr : Relaxes u g) (hl : UniformFloor u) :
    UniformlySmall (entropyAt (particles hf hb.folded hγ) u) := by
  obtain ⟨c',B,hB⟩ := hl
  have hv := hr.2.sqrt.const_mul (expense M a' c' B)
  rw [sqrt_zero,mul_zero] at hv
  have hD := (hB 0 le_rfl).exponent
  have hK : 0 ≤ 1+1/increment a' B :=
    add_nonneg zero_le_one (one_div_nonneg.mpr (increment_pos hg.bounds.decay hD).le)
  refine uniform_transfer (K := 1+1/increment a' B) (compact_small hu hf hb hγ)
    (fun s hs => stationary_fixed hu hf hb hγ hg hs) hr.1 hv ?_
  intro n hn s hs t hst
  have ht := hs.trans hst
  have hc := compare (n := n) (by omega) hg.density (hu.density ht)
    (upper_datum hg.density hg.bounds) (hB t ht) (hg.finite hf hb.folded hγ hn ht)
  exact hc.2.trans (add_le_add (mul_le_mul_of_nonneg_left
    (stationary_mono hf hb.folded hγ hg hn hs ht hst) hK) le_rfl)

end LongTime

end FengWangKac.Boltzmann
