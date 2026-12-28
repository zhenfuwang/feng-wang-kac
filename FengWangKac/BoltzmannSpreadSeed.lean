import FengWangKac.BoltzmannSpreadSeedGain

/-! # A permanent positive seed on the unit ball -/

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

def BallBound (u : ℝ → Velocity → ℝ) (s R m : ℝ) :=
  ∀ t, s ≤ t → ∀ v, ‖v‖ ≤ R → m ≤ u t v

theorem small_slope (hp : 0 ≤ K) (hr : 0 < r) (hm : 0 < m) :
    ∃ d ∈ Ioc (0 : ℝ) m, d + K*d < r := by
  obtain ⟨d,hd,he⟩ := exists_between (show 0 < min m (r/(1+K)) by positivity)
  obtain ⟨hl,hk⟩ := lt_min_iff.mp he
  exact ⟨d,⟨hd,hl.le⟩,by linarith only [(lt_div_iff₀ (by positivity : 0 < 1+K)).mp hk]⟩

theorem cubic_price (hu : Regular b γ u) (hB : CubicBound u B) : 0 ≤ basePrice b B := by
  obtain ⟨_,_,_,_,_,hf⟩ := hu.slice zero_le_one
  exact basePrice_nonneg b (cubic_nonneg (background hf) (hB 1 le_rfl))

theorem seed (hu : Regular b γ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hB : CubicBound u B) (hg : Stationary g d₀ M a A)
    (hr : Relaxes u g) :
    ∃ s ≥ 1, ∃ m ∈ Ioc (0:ℝ) 1, BallBound u s 1 m := by
  obtain ⟨m,hm,hp⟩ := compact_floor (floor_of_bounds hg.bounds)
  obtain ⟨s,hs⟩ := eventually_atTop.1
    (hr.2.eventually (gt_mem_nhds (show 0 < π*m/48 by positivity)))
  have ha := angularDensity_pos hb.lower_pos ν₀
  obtain ⟨d,⟨hd,he⟩,hk⟩ := small_slope (cubic_price hu hB)
    (show 0 < angularDensity l ν₀ * (1/4) * (π*m^2/3) / 4 by positivity)
    (show 0 < min (m/4) 1 by positivity)
  have hs' : 1 ≤ max s 1 := le_max_right _ _
  refine ⟨max s 1 + 1,by linarith,d/2,⟨by positivity,by linarith [(le_min_iff.mp he).2]⟩,?_⟩
  intro t ht v hv
  have hh : 1/2 ≤ cap 2 v := by
    refine le_trans ?_ (le_max_left _ _)
    linarith [pow_le_pow_left₀ (norm_nonneg _) hv 2]
  refine le_trans (show d/2 ≤ d*cap 2 v by nlinarith) ?_
  refine barrier hu hb hγ hB hs' (by norm_num) hd.le one_pos (by norm_num) le_rfl
    (by positivity : 0 ≤ π*m^2/3) (by rwa [div_one]) ?_ ht v
  intro t' ht' z hz d' hd'
  obtain ⟨_,_,_,_,_,hf⟩ := hu.slice (by linarith : 0 ≤ t')
  exact seed_gain hf hg hγ hm hp hz.le hd'.1 (hd'.2.trans (le_min_iff.mp he).1)
    (hs t' ((le_max_left _ _).trans ht')).le

end Spread

end FengWangKac.Boltzmann
