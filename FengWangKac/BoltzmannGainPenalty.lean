import FengWangKac.BoltzmannFourthYoung

/-! # The one-coordinate gain penalty and unbounded marginal tests -/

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

def gainPenalty (W : Rate) (f g₁ : Velocity → ℝ) :=
  ∫ v, rootPenalty (g₁ v) * gainMarginal W f v

theorem gainPenalty_nonneg (W : Rate) (hf : PositiveDensity f) (g₁ : Velocity → ℝ) :
    0 ≤ gainPenalty W f g₁ :=
  integral_nonneg fun v => mul_nonneg (rootPenalty_nonneg _) (gainMarginal_nonneg W hf v)

theorem averagedGain_integrable (hw : W.pair.Bounded K) (hf : PositiveDensity f) :
    Integrable (averagedGain W f) :=
  (W.pair.law_integrable.mp (outgoing_int hw hf)).integral_prod_left

theorem gainMarginal_integrable (hw : W.pair.Bounded K) (hf : PositiveDensity f) :
    Integrable (gainMarginal W f) :=
  (show Integrable (averagedGain W f) (volume.prod volume) from
    averagedGain_integrable hw hf).integral_prod_left

theorem gain_weighted (hi : Integrable (fun z : Event => J z.1 * outgoingMass f z) W.pair.law) :
    Integrable (fun p => J p * averagedGain W f p) ∧
      (∫ z, J z.1 * outgoingMass f z ∂W.pair.law) = ∫ p, J p * averagedGain W f p := by
  rw [Jump.law_integrable] at hi
  rw [Jump.law_integral]
  have he (z : Event) : W.pair.rate z * (J z.1 * outgoingMass f z) =
      J z.1 * (W.pair.rate z * outgoingMass f z) := mul_left_comm _ _ _
  simp only [he] at hi ⊢
  exact weighted_row (a := J) (u := fun z => W z * outgoingMass f z) hi

theorem gain_weighted_iff (hw : W.pair.Bounded K) (hf : PositiveDensity f)
    (hm : Measurable J) :
    Integrable (fun z : Event => J z.1 * outgoingMass f z) W.pair.law ↔
      Integrable (fun p => J p * averagedGain W f p) := by
  refine ⟨fun hi => (gain_weighted hi).1,fun hi => ?_⟩
  rw [Jump.law_integrable]
  simp only [mul_left_comm (W.pair.rate _) (J _)]
  exact weighted_positive (W.pair.law_integrable.mp (outgoing_int hw hf))
    (ae_of_all _ fun z => mul_nonneg (W.nonneg _) (product_pos hf _).le) hm hi

namespace Profile

theorem marginal_test (h : Profile F hf g₁ g₂) (hw : W.pair.Bounded K)
    {hn : 2 ≤ n} (ht : TrialTerms W F f hn) :
    Integrable (fun v => g₁ v * gainMarginal W f v) := by
  have hi := (h.gain_iff hw _).mpr ht.first
  have hx := (gain_weighted (J := g₁ ∘ Prod.fst) hi).1
  exact (weighted_row (μ := (volume : Measure Velocity)) (ν := volume)
    (a := g₁) (u := averagedGain W f) hx).1

theorem penalty_integrable (h : Profile F hf g₁ g₂) (hw : W.pair.Bounded K)
    {hn : 2 ≤ n} (ht : TrialTerms W F f hn) :
    Integrable (fun v => rootPenalty (g₁ v) * gainMarginal W f v) := by
  have hi := gainMarginal_integrable hw hf
  have hm : Measurable (fun v => rootPenalty (g₁ v)) :=
    (h.ma.sqrt.sub measurable_const).pow_const 2
  refine ((h.marginal_test hw ht).add hi).mono' (hm.aestronglyMeasurable.mul hi.1) ?_
  filter_upwards with v
  have hp := gainMarginal_nonneg W hf v
  rw [Real.norm_of_nonneg (mul_nonneg (rootPenalty_nonneg _) hp)]
  simpa [add_mul] using mul_le_mul_of_nonneg_right (rootPenalty_le _ (h.na v)) hp

end Profile

theorem Profile.penalty_pair (h : Profile F hf g₁ g₂) (hw : W.pair.Bounded K)
    {hn : 2 ≤ n} (ht : TrialTerms W F f hn) :
    Integrable (fun p => rootPenalty (g₁ p.1) * averagedGain W f p) ∧
    (∫ p, rootPenalty (g₁ p.1) * averagedGain W f p) = gainPenalty W f g₁ := by
  have hm : Measurable (fun v => rootPenalty (g₁ v)) :=
    (h.ma.sqrt.sub measurable_const).pow_const 2
  have hi := weighted_positive (μ := (volume : Measure Velocity)) (ν := volume)
    (u := averagedGain W f) (averagedGain_integrable hw hf)
    (ae_of_all _ (averagedGain_nonneg _ hf)) hm (h.penalty_integrable hw ht)
  exact ⟨hi,(weighted_row (a := fun v => rootPenalty (g₁ v)) (u := averagedGain W f) hi).2⟩

end FengWangKac.Boltzmann
