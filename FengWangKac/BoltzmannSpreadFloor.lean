import FengWangKac.BoltzmannSpreadHeight

/-! # A time-independent Gaussian floor from a cubic bound and relaxation -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Spread
open LongTime Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {z y : Velocity} {U : Frame} {X₀ : Spin} {κ η d₀ ρ : ℝ} {j₀ k₀ : ℕ}

theorem late_floor (hu : Regular b γ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hB : CubicBound u B) (hg : Stationary g d₀ M a A)
    (hr : Relaxes u g) :
    ∃ s ≥ 1, ∃ c C, ∀ t, s ≤ t → Floor (u t) c C := by
  obtain ⟨s,hs,m,hm,K,hK,hi⟩ := iterate hu hb hγ hB hg hr
  obtain ⟨C,hC,h⟩ := height_lower hK hm
  refine ⟨s,hs,exp (-C),8*C,fun t ht => ⟨by positivity,by positivity,fun v => ?_⟩⟩
  obtain ⟨j,hv,hj⟩ := cover v
  refine le_trans ?_ ((h j).trans (hi j t ht v hv))
  rw [bell,← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hj hC.le]

theorem weaken (hf : Floor f c A) (hc : 0 < d) (hd : d ≤ c) (ha : A ≤ D) :
    Floor f d D := by
  refine ⟨hc,hf.exponent.trans_le ha,fun v => le_trans ?_ (hf.lower v)⟩
  exact mul_le_mul hd (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg ha) (sq_nonneg _)))
      (Real.exp_pos _).le hf.amplitude.le

theorem uniform_floor (hu : Regular b γ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hB : CubicBound u B) (hg : Stationary g d₀ M a A)
    (hr : Relaxes u g) : UniformFloor u := by
  obtain ⟨s,hs,c,C,hc⟩ := late_floor hu hb hγ hB hg hr
  obtain ⟨d,M,l,D,L,hl⟩ := hu s (zero_le_one.trans hs)
  have hp := lt_min hl.initial.bounds.lower_pos (hc s le_rfl).amplitude
  refine ⟨min d c,max D C,fun t ht => ?_⟩
  rcases le_total t s with he|he
  · exact weaken (floor_of_bounds (hl.slice t ⟨ht,he⟩).bounds) hp
      (min_le_left _ _) (le_max_left _ _)
  exact weaken (hc t he) hp (min_le_right _ _) (le_max_right _ _)

end Spread

end FengWangKac.Boltzmann
