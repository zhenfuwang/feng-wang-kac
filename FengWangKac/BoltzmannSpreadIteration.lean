import FengWangKac.BoltzmannSpreadStep

/-! # Geometric increments and the iteration at a common finite time -/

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

def width (j : ℕ) : ℝ := (1/2)^j / 32

theorem width_mem (j : ℕ) : width j ∈ Ioc (0:ℝ) (1/32) :=
  ⟨by unfold width; positivity,div_le_div_of_nonneg_right
    (pow_le_one₀ (by norm_num) (by norm_num) (n := j)) (by norm_num)⟩

theorem width_succ (j : ℕ) : width (j+1) = width j / 2 := by
  unfold width
  rw [pow_succ]
  ring

def start (s : ℝ) (j : ℕ) := s + 1/16 - 2*width j

theorem start_mem (hs : 1 ≤ s) (j : ℕ) : start s j ∈ Icc 1 (s + 1/16) := by
  obtain ⟨hp,he⟩ := width_mem j
  unfold start
  constructor <;> linarith

theorem start_succ (s : ℝ) (j : ℕ) : start s (j+1) = start s j + width j := by
  unfold start
  rw [width_succ]
  ring

def radius : ℕ → ℝ
  | 0 => 1
  | j + 1 => outer (2*width j) (radius j)

theorem radius_one (j : ℕ) : 1 ≤ radius j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    exact ih.trans (radius_grows (zero_le_one.trans ih) (by linarith [(width_mem j).2]))

def height (K m : ℝ) : ℕ → ℝ
  | 0 => m
  | j + 1 => K * (height K m j)^2 * (width j)^6

theorem height_mem (hK : K ∈ Ioc (0:ℝ) (1/4)) (hm : m ∈ Ioc (0:ℝ) 1)
    (j : ℕ) : height K m j ∈ Ioc (0:ℝ) 1 := by
  induction j with
  | zero => exact hm
  | succ j ih =>
    rw [height]
    have hp := hK.1
    have hw := (width_mem j).1
    have ht := ih.1
    exact ⟨by positivity,(height_limit hK ih (width_mem j) 6).trans (by linarith [ih.2])⟩

theorem iterate (hu : Regular b γ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hB : CubicBound u B) (hg : Stationary g d₀ M a A)
    (hr : Relaxes u g) :
    ∃ s ≥ 1, ∃ m ∈ Ioc (0:ℝ) 1, ∃ K ∈ Ioc (0:ℝ) (1/4),
      ∀ j, BallBound u s (radius j) (height K m j) := by
  obtain ⟨s,hs,m,hm,hf⟩ := seed hu hb hγ hB hg hr
  obtain ⟨K,hK,hstep⟩ := expansion hu hb hγ hB
  refine ⟨s+1/16,by linarith,m,hm,K,hK,fun j => ?_⟩
  suffices h : BallBound u (start s j) (radius j) (height K m j) from
    fun t ht => h t ((start_mem hs j).2.trans ht)
  induction j with
  | zero =>
    rw [show start s 0 = s by unfold start width; norm_num]
    exact hf
  | succ j ih =>
    rw [start_succ]
    exact hstep (start_mem hs j).1 (radius_one j) (height_mem hK hm j) (width_mem j) ih

end Spread

end FengWangKac.Boltzmann
