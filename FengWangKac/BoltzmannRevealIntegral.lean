import FengWangKac.BoltzmannRevealRow

/-! # Fubini for the conditional gain penalty and its increment -/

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

def gainWeighted (W : Rate) (f : Velocity → ℝ) (J : Pair → ℝ) (p : Pair) :=
  J p * f p.2 * gainMarginal W f p.1

def gainRow (hf : PositiveDensity f) (J : Pair → ℝ) (v : Velocity) :=
  ∫ w, J (v,w) ∂reference hf

theorem gainRow_integral (W : Rate) (hf : PositiveDensity f) (J : Pair → ℝ) (v : Velocity) :
    (∫ w, gainWeighted W f J (v,w)) = gainRow hf J v * gainMarginal W f v := by
  rw [gainRow,hf.integral_law,← integral_mul_const]
  rfl

theorem Profile.gain_weight (h : Profile F hf g₁ g₂) (hw : W.pair.Bounded K)
    {hn : 2 ≤ n} (ht : TrialTerms W F f hn) (hm : Measurable f)
    (hj : Measurable J) (hp : ∀ p, 0 ≤ J p)
    (hr : ∀ᵐ v ∂volume, Expected (reference hf) (fun w => J (v,w)) (g₁ v + 1)) :
    Integrable (gainWeighted W f J) ∧
    Integrable (fun v => gainRow hf J v * gainMarginal W f v) ∧
    (∫ p, gainWeighted W f J p) = ∫ v, gainRow hf J v * gainMarginal W f v := by
  have he : Measurable (gainWeighted W f J) :=
    (hj.mul (hm.comp measurable_snd)).mul
      ((gainMarginal_measurable W hm).comp measurable_fst)
  have hh (p : Pair) : 0 ≤ gainWeighted W f J p :=
    mul_nonneg (mul_nonneg (hp _) (hf.pos _).le) (gainMarginal_nonneg W hf _)
  have hi : Integrable (gainWeighted W f J) (volume.prod volume) := by
    refine (integrable_prod_iff he.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards [hr] with v hv
      exact ((velocityLaw_integrable hf).mp hv.integrable).mul_const (gainMarginal W f v)
    refine ((h.marginal_test hw ht).add (gainMarginal_integrable hw hf)).mono'
      he.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [hr] with v hv
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [Real.norm_of_nonneg (hh _),gainRow_integral W hf]
    simpa [add_mul] using mul_le_mul_of_nonneg_right hv.le (gainMarginal_nonneg W hf v)
  refine ⟨hi,?_,(integral_prod _ hi).trans (integral_congr_ae
    (ae_of_all _ (gainRow_integral W hf J)))⟩
  exact hi.integral_prod_left.congr (ae_of_all _ (gainRow_integral W hf J))

def revealedPenalty (W : Rate) (f g₁ : Velocity → ℝ) (g₂ : Pair → ℝ) (w : Velocity) :=
  ∫ v, revealedGap g₁ g₂ (v,w) * gainMarginal W f v

def nextPenalty (W : Rate) (f g₁ : Velocity → ℝ) (g₂ : Pair → ℝ) :=
  ∫ w, revealedPenalty W f g₁ g₂ w * f w

theorem revealedPenalty_row (W : Rate) (f g₁ : Velocity → ℝ) (g₂ : Pair → ℝ) (w : Velocity) :
    (∫ v, gainWeighted W f (revealedGap g₁ g₂) (v,w)) =
      revealedPenalty W f g₁ g₂ w * f w := by
  rw [revealedPenalty,← integral_mul_const]
  exact integral_congr_ae (ae_of_all _ fun v => mul_right_comm _ _ _)

theorem Profile.revealed_penalty (h : Profile F hf g₁ g₂) (hw : W.pair.Bounded K)
    {hn : 2 ≤ n} (ht : TrialTerms W F f hn) (hm : Measurable f) :
    Integrable (fun w => revealedPenalty W f g₁ g₂ w * f w) ∧
    Integrable (fun v => gainRow hf (revealedGap g₁ g₂) v * gainMarginal W f v) ∧
    (∫ v, gainRow hf (revealedGap g₁ g₂) v * gainMarginal W f v) =
      nextPenalty W f g₁ g₂ := by
  obtain ⟨hi,hj,he⟩ := h.gain_weight hw ht hm (measurable_revealedGap h.ma h.mb)
    (fun _ => gap_nonneg _ _) (h.revealed_row.mono fun _ hx => hx.1)
  change Integrable _ (volume.prod volume) at hi
  have hx := ae_of_all (volume : Measure Velocity) (revealedPenalty_row W f g₁ g₂)
  exact ⟨hi.integral_prod_right.congr hx,hj,he.symm.trans
    ((integral_prod_symm _ hi).trans (integral_congr_ae hx))⟩

end FengWangKac.Boltzmann
