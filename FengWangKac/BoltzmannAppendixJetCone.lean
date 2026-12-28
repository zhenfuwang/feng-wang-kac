import FengWangKac.BoltzmannAppendixJetGain

/-! # A common exponential envelope for the two principal contact integrands -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
namespace Transport
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}
variable {V₁ V₂ V₃ X₀ : Velocity} {F₀ F₁ F₂ : Frame} {x₁ x₂ : Spin} {r₁ r₂ α₁ α₂ N : ℝ}
variable {a₁ a₂ b₁ b₂ : Velocity} {𝒜 𝒝 : Bilinear} {𝒢 ℋ : Covector}

def gainRatio (f : Velocity → ℝ) (v a b : Velocity) := f a * f b / f v

def saving (f : Velocity → ℝ) (C s θ : ℝ) (a b : Velocity) :=
  discount θ (height C s f a) (height C s f b)

def firstBracket (f : Velocity → ℝ) (K θ : ℝ) (F : Frame) (v a b ξ : Velocity) :=
  1 + 2 * slope f v ξ * (slopeGain f θ F a b ξ - slope f v ξ) / K

def secondBracket (f : Velocity → ℝ) (K θ : ℝ) (F : Frame) (v a b ξ η : Velocity) :=
  1 + (bendGain f θ F a b ξ η - bend f v ξ η) / K

theorem gainRatio_pos (hw : Weight f c C s A) (v a b : Velocity) :
    0 < gainRatio f v a b := div_pos (mul_pos (hw.pos a) (hw.pos b)) (hw.pos v)

theorem first_principal (hw : Weight f c C s A) (h : SlopeTouch f C s K v ξ)
    (hθ : FoldAngle θ) (F : Frame) (a b : Velocity) :
    firstBracket f K θ F v a b ξ ≤ 1 + level C s - log (gainRatio f v a b) -
      saving f C s θ a b := by
  have hk := zero_lt_one.trans_le h.one
  have h₁ := slopeGain_sq hw h.cap hk.le hθ F a b h.unit
  have h₂ : slope f v ξ ^ 2 = K * height C s f v := by rw [h.contact,h.equality]
  rw [firstBracket,gainRatio,saving,add_sub_assoc,← hw.pair,add_sub_assoc,
    add_le_add_iff_left,div_le_iff₀ hk]
  linarith only [h₁,h₂,sq_nonneg (slopeGain f θ F a b ξ - slope f v ξ)]

theorem second_principal (hw : Weight f c C s A) (h : BendTouch f C s K v ξ η)
    (hθ : FoldAngle θ) (F : Frame) (a b : Velocity) :
    secondBracket f K θ F v a b ξ η ≤ 1 + level C s - log (gainRatio f v a b) -
      saving f C s θ a b := by
  have hk := zero_lt_one.trans_le h.one
  have h₁ := (le_abs_self _).trans (bendGain_abs hw h.gradient h.cap hk.le hθ F a b h.left h.right)
  rw [secondBracket,gainRatio,saving,add_sub_assoc,← hw.pair,add_sub_assoc,
    add_le_add_iff_left,div_le_iff₀ hk]
  linarith only [h₁,h.contact]

theorem exponential_envelope {x y z D : ℝ} (hx : 0 < x) (hy : y ≤ 1 + z - log x - d) :
    x * (y + D) ≤ exp (z + D - d) := by
  have he : y + D ≤ (z + D - d - log x) + 1 := by linarith only [hy]
  refine (mul_le_mul_of_nonneg_left (he.trans (Real.add_one_le_exp _)) hx.le).trans_eq ?_
  rw [exp_sub _ (log x),exp_log hx,mul_div_cancel₀ _ hx.ne']

theorem saving_nonneg (f : Velocity → ℝ) (C s θ : ℝ) (a b : Velocity) :
    0 ≤ saving f C s θ a b := le_max_left _ _

theorem saving_small (hw : Weight f c C s A) (hθ : FoldAngle θ) (hs : θ ≤ 1/2)
    (a b : Velocity) :
    height C s f b/2 - 4*θ^2*height C s f a ≤ saving f C s θ a b := by
  refine le_trans ?_ (le_max_right _ _)
  have h₁ : 1/2 ≤ 3/4-θ^2 := by nlinarith only [hs,hθ.1]
  have he := mul_le_mul_of_nonneg_right h₁ (hw.positive b).le
  linarith only [he]

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
