import FengWangKac.BoltzmannLongRenyi

/-! # Late entropy control from the Maxwellian and a single uniform lower envelope -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace LongTime
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}

def increment (a D : ℝ) := min 1 (a / (4*D))

theorem increment_pos (ha : 0 < a) (hd : 0 < D) : 0 < increment a D := by
  unfold increment
  positivity

theorem small (ha : 0 < a) (hd : 0 < D) :
    increment a D * D ≤ a/2 ∧ (2*increment a D) * D ≤ a/2 := by
  have h : increment a D ≤ a/(4*D) := min_le_right _ _
  have hs := (le_div_iff₀ (by positivity : 0 < 4*D)).mp h
  constructor <;> linarith

def expense (C a d D : ℝ) :=
  √(max 1 (price C a d (2*increment a D))) / increment a D

theorem expense_pos (ha : 0 < a) (hd : 0 < D) (C d : ℝ) : 0 < expense C a d D :=
  div_pos (sqrt_pos.mpr (lt_max_of_lt_left zero_lt_one)) (increment_pos ha hd)

theorem compare (hn : 0 < n) (hf : PositiveDensity f) (hg : PositiveDensity g)
    (hc : GaussianDatum f C a) (hd : Floor g d D) (hF : EntropyPair F (tensorDensity f)) :
    EntropyPair F (tensorDensity g) ∧
    normalizedEntropy F (tensorDensity g) ≤
      (1+1/increment a D) * normalizedEntropy F (tensorDensity f) +
      expense C a d D * √(velocityL1 g f) := by
  have hr := increment_pos hc.decay hd.exponent
  obtain ⟨hs,hs'⟩ := small hc.decay hd.exponent
  have hi := (one_sided hf hg hc hd hr.le hs).1
  obtain ⟨hj,hb⟩ := one_sided hf hg hc hd (by positivity) hs'
  have he := renyi_interpolation (lt_max_of_lt_left zero_lt_one) hr (min_le_left _ _)
    hf hg hi hj (hb.trans (le_max_right 1 _))
  obtain ⟨hx,hy⟩ := entropy_change_of_reference hn hr hf hg hi hF
  rw [velocityL1_comm g f,sqrt_eq_rpow]
  exact ⟨hx,hy.trans (add_le_add le_rfl he)⟩

end LongTime

end FengWangKac.Boltzmann
