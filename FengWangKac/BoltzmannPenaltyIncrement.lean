import FengWangKac.BoltzmannRevealIntegral

/-! # Exact increment of the gain-weighted penalty on revealing one velocity -/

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

theorem gainWeighted_nonneg (W : Rate) (hf : PositiveDensity f)
    (hj : ∀ p, 0 ≤ J p) (p : Pair) : 0 ≤ gainWeighted W f J p :=
  mul_nonneg (mul_nonneg (hj _) (hf.pos _).le) (gainMarginal_nonneg W hf _)

theorem Profile.penalty_increment (h : Profile F hf g₁ g₂) (hw : W.pair.Bounded K)
    {hn : 2 ≤ n} (ht : TrialTerms W F f hn) (hm : Measurable f) :
    Integrable (gainWeighted W f (revealedIncrement g₁ g₂)) ∧
    (∫ p, gainWeighted W f (revealedIncrement g₁ g₂) p) =
      nextPenalty W f g₁ g₂ - gainPenalty W f g₁ := by
  have hr : ∀ᵐ v ∂volume, Expected (reference hf)
      (fun w => revealedIncrement g₁ g₂ (v,w)) (g₁ v+1) := by
    filter_upwards [h.revealed_row] with v hv
    exact ⟨hv.2.1,hv.2.2.le.trans ((sub_le_self _ (rootPenalty_nonneg _)).trans hv.1.le)⟩
  obtain ⟨hi,_,he⟩ := h.gain_weight hw ht hm (measurable_revealedIncrement h.ma h.mb)
    (fun _ => rootIncrement_nonneg _ _ _) hr
  obtain ⟨_,hj,hk⟩ := h.revealed_penalty hw ht hm
  refine ⟨hi,he.trans ?_⟩
  rw [← hk,gainPenalty,← integral_sub hj (h.penalty_integrable hw ht)]
  refine integral_congr_ae ?_
  filter_upwards [h.revealed_row] with v hv
  rw [gainRow,hv.2.2,sub_mul]
  rfl

theorem Profile.penalty_monotone (h : Profile F hf g₁ g₂) (hw : W.pair.Bounded K)
    {hn : 2 ≤ n} (ht : TrialTerms W F f hn) (hm : Measurable f) :
    gainPenalty W f g₁ ≤ nextPenalty W f g₁ g₂ := by
  rw [← sub_nonneg,← (h.penalty_increment hw ht hm).2]
  exact integral_nonneg (gainWeighted_nonneg W hf (fun _ => rootIncrement_nonneg _ _ _))

end FengWangKac.Boltzmann
