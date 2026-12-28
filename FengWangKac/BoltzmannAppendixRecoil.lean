import FengWangKac.BoltzmannAppendixGain

/-! # Reflection of the outgoing displacement and a one-sided second difference -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}

open Decay

def reverseGain (f g : Velocity → ℝ) (ε : ℝ) (v : Velocity) (s : ℝ) (x : Spin) :=
  mask ε s x.1 * (f (v-recoil s x)*g (partner v x))

theorem reflected_gain (hf : Input f L) (hg : Input g B) (hγ : VerySoft γ) (s ε : ℝ)
    (v : Velocity) :
    Integrable (reverseGain f g ε v s) (spinLaw γ) ∧
      (∫ x, reverseGain f g ε v s x ∂spinLaw γ) = ∫ x, movedGain f g ε v s x ∂spinLaw γ := by
  obtain ⟨T,hT,hr,hp⟩ := transverse_flip γ
  have hi : Integrable (movedGain f g ε v s) (spinLaw γ) :=
    masked_int (moved_int hf hg hγ v s) ε s
  have he : reverseGain f g ε v s = movedGain f g ε v s ∘ T := by
    funext x
    have hm : |(T x).1| = |x.1| := by rw [← speed_partner v,hp,speed_partner]
    simp only [reverseGain,movedGain,Function.comp_apply,mask,hm,hp,recoil,hr,smul_neg,sub_eq_add_neg]
  rw [he]
  exact ⟨hT.integrable_comp_of_integrable hi,integral_preserving hT hi.aestronglyMeasurable⟩

theorem central_lower (hf : Second 8 f L) (hn : ∀ v, 0 ≤ f v) (v z : Velocity) :
    2*f v ≤ f (v+z) + f (v-z) + 2*(L*tail 8 v)*‖z‖^2 := by
  have hp := mul_nonneg hf.nonneg (tail_pos 8 v).le
  by_cases h : ‖z‖ ≤ 1
  · have hs := hf.mirror h (by rw [norm_neg]; exact h : ‖-z‖ ≤ 1)
      (by simp) v
    rw [inc,inc,← sub_eq_add_neg,add_neg_cancel,norm_zero,zero_add,norm_neg] at hs
    linarith only [(abs_le.mp hs).1,mul_nonneg hp (sq_nonneg ‖z‖)]
  have hl := (le_abs_self _).trans (hf.value v)
  have hb : 1 ≤ ‖z‖^2 := one_le_pow₀ (le_of_not_ge h)
  linarith only [hl,le_mul_of_one_le_right hp hb,hn (v+z),hn (v-z)]

theorem recoil_cost (hf : Second 8 f L) (hn : ∀ v, 0 ≤ f v) (hg : Input g B)
    (hs : FoldAngle s) (ε : ℝ) (v : Velocity) (x : Spin) :
    2*loss f g ε v s x ≤ movedGain f g ε v s x + reverseGain f g ε v s x +
      (8*L*tail 8 v*sin s^2) * (spinWeight x*g (partner v x)) := by
  have hh := (central_lower hf hn v (recoil s x)).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (recoil_sq hs x)
      (mul_nonneg zero_le_two (mul_nonneg hf.nonneg (tail_pos _ _).le))))
  have he := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (hg.nonneg (partner v x)))
    (mask_range ε s x.1).1
  have hl := hf.nonneg
  have ht := tail_pos 8 v
  have hw := zero_le_one.trans (spinWeight_one x)
  have hp := hg.nonneg (partner v x)
  have hu := mul_le_of_le_one_left (show 0 ≤ 8*L*tail 8 v*sin s^2 * (spinWeight x*g (partner v x))
    by positivity) (mask_range ε s x.1).2
  unfold loss movedGain reverseGain
  linarith only [he,hu]

end Appendix

end FengWangKac.Boltzmann
