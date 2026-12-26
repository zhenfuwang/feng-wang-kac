import FengWangKac.SpatialProfile

/-!
# Changing the reference in the weak score identity

All reference scores are evaluated on a fixed energy sublevel. We can
therefore pass between absolute and relative scores without a growth
assumption on the tails of the reference score.
-/

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace FengWangKac

variable {N : ℕ} {K : ℝ} {F : Configuration N → ℝ} {f g : Velocity → ℝ}
  {A P : Configuration N → Configuration N}

structure HasWeakScore (F : Configuration N → ℝ) (A : Configuration N → Configuration N) :
    Prop where
  integrable : ∀ i, Integrable (fun V => F V • A V i)
  weak : ∀ (i : Fin N) (X : Configuration N → Velocity),
    ContDiff ℝ 1 X → HasCompactSupport X →
    (∫ V, particleDivergence X i V * F V) = -(∫ V, ⟪A V i, X V⟫_ℝ * F V)

def shiftScore (g : Velocity → ℝ) (A : Configuration N → Configuration N)
    (V : Configuration N) := A V - productScore g V

@[simp] theorem absolute_shiftScore (g : Velocity → ℝ) (A : Configuration N → Configuration N) :
    absoluteScore g (shiftScore g A) = A := by
  ext V
  simp [absoluteScore, shiftScore]

private theorem score_norm_support {E : Type*} [NormedAddCommGroup E] (X : Configuration N → E) :
    Function.support (fun V => ‖X V‖) ⊆ Function.support X := by
  intro V h hz
  exact h (by simp [hz])

private theorem score_shift_integrable (hi : Integrable F)
    (hs : Function.support F ⊆ lowEnergy K N) (hc : Continuous (logGradient f)) (i : Fin N) :
    Integrable (fun V => F V • logGradient f (V i)) := by
  have h : Continuous (fun V : Configuration N => logGradient f (V i)) := hc.comp (continuous_apply i)
  refine (integrable_mul_lowEnergy hi.norm ((score_norm_support _).trans hs) h.norm).mono'
    (hi.aestronglyMeasurable.smul h.aestronglyMeasurable) ?_
  filter_upwards with V
  rw [norm_smul, mul_comm]

private theorem score_pair_integrable {i : Fin N} (hi : Integrable (fun V => F V • P V i))
    (hs : Function.support F ⊆ lowEnergy K N) {X : Configuration N → Velocity}
    (hc : Continuous X) : Integrable (fun V => ⟪P V i, X V⟫_ℝ * F V) := by
  have hs' : Function.support (fun V => F V • P V i) ⊆ lowEnergy K N := by
    intro V hv
    exact hs (show F V ≠ 0 from fun h => hv (by simp [h]))
  refine (integrable_mul_lowEnergy hi.norm ((score_norm_support _).trans hs') hc.norm).mono'
    ?_ ?_
  · have h : AEStronglyMeasurable (fun V => ⟪F V • P V i, X V⟫_ℝ) volume :=
      (continuous_fst.inner (𝕜 := ℝ) continuous_snd :
        Continuous (fun z : Velocity × Velocity => ⟪z.1, z.2⟫_ℝ)).comp_aestronglyMeasurable
        (hi.aestronglyMeasurable.prodMk hc.aestronglyMeasurable)
    simpa only [real_inner_smul_left, mul_comm] using h
  · filter_upwards with V
    rw [mul_comm, ← real_inner_smul_left, mul_comm]
    exact norm_inner_le_norm _ _

theorem HasWeakRelativeScore.absolute (h : HasWeakRelativeScore F f P)
    (hi : Integrable F) (hs : Function.support F ⊆ lowEnergy K N)
    (hc : Continuous (logGradient f)) : HasWeakScore F (absoluteScore f P) := by
  constructor
  · intro i
    simp only [absoluteScore, Pi.add_apply, productScore, smul_add]
    exact (h.integrable i).add (score_shift_integrable hi hs hc i)
  intro i X hx hk
  have hd := integrable_mul_lowEnergy hi hs (continuous_particleDivergence hx i)
  have ht := integrable_mul_lowEnergy hi hs (hx.continuous.inner (hc.comp (continuous_apply i)))
  simp only [Function.comp_apply] at ht
  have he := h.weak i X hx hk
  simp only [add_mul] at he
  rw [integral_add hd ht] at he
  have hX := score_pair_integrable (h.integrable i) hs hx.continuous
  simp only [absoluteScore, Pi.add_apply, productScore, inner_add_left,
    real_inner_comm _ (logGradient f _), add_mul]
  rw [integral_add hX ht]
  linarith only [he]

theorem HasWeakScore.relative (h : HasWeakScore F A)
    (hi : Integrable F) (hs : Function.support F ⊆ lowEnergy K N)
    (hc : Continuous (logGradient g)) : HasWeakRelativeScore F g (shiftScore g A) := by
  constructor
  · intro i
    simp only [shiftScore, Pi.sub_apply, productScore, smul_sub]
    exact (h.integrable i).sub (score_shift_integrable hi hs hc i)
  intro i X hx hk
  have hd := integrable_mul_lowEnergy hi hs (continuous_particleDivergence hx i)
  have ht := integrable_mul_lowEnergy hi hs (hx.continuous.inner (hc.comp (continuous_apply i)))
  simp only [Function.comp_apply] at ht
  have hX := score_pair_integrable (h.integrable i) hs hx.continuous
  simp only [shiftScore, Pi.sub_apply, productScore, inner_sub_left,
    real_inner_comm _ (logGradient g _), add_mul, sub_mul]
  rw [integral_add hd ht, integral_sub hX ht, h.weak i X hx hk]
  ring

end FengWangKac
