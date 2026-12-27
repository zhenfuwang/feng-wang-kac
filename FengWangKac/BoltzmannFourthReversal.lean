import FengWangKac.BoltzmannFourthFlux

/-! # Justification and cancellation of the fourth-root reversal test -/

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
variable {rate source : ℝ → ℝ}
variable {hf : PositiveDensity f} {g₁ : Velocity → ℝ} {g₂ : Pair → ℝ}
variable {B₁ B₂ B₃ κ₀ : ℝ} {r₀ r₁ r₂ r₃ : ℝ}

theorem measurable_fourthTest (hm : Measurable g₂) (s : ℝ) :
    Measurable (fourthTest s g₂) :=
  Measurable.ite (measurableSet_le continuous_pairSize.measurable measurable_const)
    ((measurable_const.mul hm.sqrt.sqrt).sub measurable_const) measurable_const

theorem fourthTest_lower (s : ℝ) (g₂ : Pair → ℝ) (p : Pair) :
    -2 ≤ fourthTest s g₂ p := by
  unfold fourthTest fourthPower
  split
  · linarith only [sqrt_nonneg (√(g₂ p))]
  norm_num

theorem Profile.tail_density_int (h : Profile F hf g₁ g₂) (s : ℝ) :
    Integrable (tailDensity s f g₂) := by
  have hm := (measurableSet_le continuous_pairSize.measurable
    (measurable_const (a := s))).compl
  convert h.pair_int.indicator hm using 1
  funext p
  by_cases he : pairSize p ≤ s <;> simp [tailDensity,indicator,he]

theorem Profile.reversal_cancel (h : Profile F hf g₁ g₂) (hw : W.pair.Bounded K)
    {s : ℝ} (hi : Integrable (fun z : Event => fourthTest s g₂ z.1 * outgoingMass f z)
      W.pair.law) :
    Integrable (fun z => reversalTest s f g₂ (reversal z) - reversalTest s f g₂ z)
      W.pair.law ∧
    (∫ z, reversalTest s f g₂ (reversal z) - reversalTest s f g₂ z ∂W.pair.law) = 0 := by
  have hj : Integrable (reversalTest s f g₂) W.pair.law :=
    hi.add (hw.source (h.tail_density_int s))
  have hp : MeasurePreserving reversal W.pair.law W.pair.law := W.pair.balanced
  have hk := hp.integrable_comp_of_integrable hj
  exact ⟨hk.sub hj,(integral_sub' hk hj).trans
    (sub_eq_zero.mpr (hp.integral_comp' (reversalTest s f g₂)))⟩

theorem Profile.fourth_test_int (h : Profile F hf g₁ g₂) (hw : W.pair.Bounded K)
    {hn : 2 ≤ n} (ht : TrialTerms W F f hn) (hm : Measurable f) (s : ℝ) (hi : Integrable J)
    (he : ∀ᵐ p ∂volume, fourthDebit s g₁ g₂ p * averagedGain W f p ≤ J p) :
    Integrable (fun z : Event => fourthTest s g₂ z.1 * outgoingMass f z) W.pair.law := by
  have hu := (gain_weighted (J := fun p => g₁ p.1 + g₁ p.2) (h.mixed_sum_int hw ht)).1
  have ha := (averagedGain_integrable hw hf).const_mul 2
  apply (gain_weighted_iff hw hf (measurable_fourthTest h.mb s)).mpr
  refine ((hi.norm.add hu).add ha).mono'
    ((measurable_fourthTest h.mb s).mul (measurable_averagedGain hm W)).aestronglyMeasurable ?_
  filter_upwards [he] with p hp
  have hx := averagedGain_nonneg W hf p
  have hy := mul_nonneg (add_nonneg (h.na p.1) (h.na p.2)) hx
  simp only [Real.norm_eq_abs,Pi.add_apply]
  unfold fourthDebit at hp
  apply abs_le.mpr
  constructor
  · linarith only [mul_le_mul_of_nonneg_right (fourthTest_lower s g₂ p) hx,hy,abs_nonneg (J p)]
  linarith only [hp,le_abs_self (J p),hx]

end FengWangKac.Boltzmann
