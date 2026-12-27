import FengWangKac.BoltzmannBandProduction

/-! # Collision-invariant truncations at fixed pair energy -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}

def energyCut (m : ℝ) : EventCut where
  region := {z | m ≤ pairSize z.1}
  measurable := measurableSet_le measurable_const
    (continuous_pairSize.measurable.comp measurable_fst)
  reverse z := by
    change m ≤ pairSize (before (reversal z)) ↔ m ≤ pairSize z.1
    rw [before_reverse,after,pairSize_outgoing]
  exchange z := by
    change m ≤ pairSize z.1.swap ↔ m ≤ pairSize z.1
    rw [pairSize_swap]
  mirror _ _ := Iff.rfl

def AboveEnergy (W : Rate) (m : ℝ) : Prop :=
  ∀ z : Event, W z ≠ 0 → m ≤ pairSize z.1

theorem above_energy (m : ℝ) (W : Rate) : AboveEnergy ((energyCut m).keep W) m :=
  fun _ h => (energyCut m).support h

theorem AboveEnergy.mono (h : AboveEnergy W m) (hw : ∀ z, W' z ≤ W z) : AboveEnergy W' m :=
  fun z hz => h z (((W'.nonneg z).lt_of_ne hz.symm).trans_le (hw z)).ne'

theorem AboveEnergy.zero (h : AboveEnergy W m) (hp : pairSize p < m) (f : Velocity → ℝ) :
    excess W f p = 0 := by
  have hz (σ : Direction) : W (p,σ) = 0 :=
    Classical.byContradiction fun hh => hp.not_ge (h (p,σ) hh)
  simp [excess,hz]

theorem excess_floor (hf : PositiveDensity f) (hw : W.pair.Bounded K) (p : Pair) :
    -excess W f p ≤ K := by
  rw [excess,← integral_neg]
  by_cases hi : Integrable (fun σ => -(W (p,σ) * (gainRatio f (p,σ) - 1))) surface
  · refine (integral_mono hi (hw.integrable p) (fun σ => ?_)).trans (hw.bound p)
    change -(W (p,σ) * (gainRatio f (p,σ) - 1)) ≤ W (p,σ)
    linarith only [mul_nonneg (W.nonneg (p,σ)) (gainRatio_pos hf (p,σ)).le]
  rw [integral_undef hi]
  exact hw.nonneg

theorem AboveEnergy.loss (h : AboveEnergy W m) (hf : PositiveDensity f)
    (hw : W.pair.Bounded K) (hv : highMark m v = 0) (w : Velocity) :
    -excess W f (v,w) ≤ K * highMark m w := by
  rcases lt_or_ge (pairSize (v,w)) m with hp | hp
  · rw [h.zero hp,neg_zero]
    exact mul_nonneg hw.nonneg (highMark_nonneg _ _)
  have hh := eitherMark_one hp
  change 1 ≤ highMark m v + highMark m w at hh
  rw [hv,zero_add] at hh
  exact (excess_floor hf hw _).trans (le_mul_of_one_le_right hw.nonneg hh)

theorem AboveEnergy.projection (h : AboveEnergy W m) (hf : PositiveDensity f)
    (hg : TwoGaussians f c C a A) (hw : W.pair.Bounded K) (hv : highMark m v = 0) :
    -Boltzmann.projection W f v ≤ K * (linearMoment C a * bandTail (a/128) m^16) := by
  rw [Boltzmann.projection,← hf.integral_law (fun w => excess W f (v,w)),← integral_neg]
  have hh := (hg.high_mark hf m).scale hw.nonneg
  by_cases hi : Integrable (fun w => -excess W f (v,w)) (hf.law : Measure Velocity)
  · exact (integral_mono hi hh.integrable (h.loss hf hw hv)).trans hh.le
  rw [integral_undef hi]
  exact mul_nonneg hw.nonneg
    (mul_nonneg (linearMoment_nonneg hg.upper_pos.le a) (by positivity))

end FengWangKac.Boltzmann
