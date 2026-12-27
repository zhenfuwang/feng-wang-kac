import FengWangKac.SharpDualPassive
import FengWangKac.SharpSkewWeak

/-! # Weak score tests with arbitrary integrable passive multipliers -/

noncomputable section
open MeasureTheory Real
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.DualFlux.Split

variable {N n m : ℕ} (e : Split N n m) {P : Configuration N → ℝ}
  {A : Configuration N → Configuration N} {X : Configuration N → Velocity}

def weakTest (P : Configuration N → ℝ) (A : Configuration N → Configuration N)
    (X : Configuration N → Velocity) (i : Fin N) (V : Configuration N) :=
  (particleDivergence X i V + ⟪A V i,X V⟫_ℝ) * P V

theorem passive_gradient (a : Configuration n → ℝ) (j : Fin m) (V : Configuration N) :
    particleGradient (a ∘ passive e) (right e j) V = 0 := by
  simp only [particleGradient,Function.comp_apply,passive_update]
  simp [gradient]

theorem weak_passive (ha : HasWeakScore P A) (hi : Integrable P)
    (j : Fin m) (hX : ContDiff ℝ 1 X)
    (ix : Integrable (weakTest P A X (right e j)))
    (ir : Integrable (fun V => ⟪V (right e j),X V⟫_ℝ * P V))
    (w : Configuration n → ℝ)
    (hw : Integrable (fun V => w (passive e V) * weakTest P A X (right e j) V)) :
    (∫ V, w (passive e V) * weakTest P A X (right e j) V) = 0 := by
  refine passive_extension e ix ?_ w hw
  intro a h₁ h₂
  let b := a ∘ passive e
  let i := right e j
  have hb : ContDiff ℝ 1 b := (h₁.comp (passive_smooth e)).of_le (by simp)
  have hc : ∃ C, ∀ V, ‖b V‖ ≤ C := by
    obtain ⟨C,hC⟩ := h₂.exists_bound_of_continuous h₁.continuous
    exact ⟨C,fun V => hC _⟩
  have hx := ix.bdd_mul hb.continuous.aestronglyMeasurable hc
  have hr := ir.bdd_mul hb.continuous.aestronglyMeasurable hc
  let Y (V) := b V • X V
  have hy : ContDiff ℝ 1 Y := hb.smul hX
  have he (V) : a (passive e V) * weakTest P A X i V =
      (particleDivergence Y i V + ⟪A V i,Y V⟫_ℝ) * P V := by
    unfold Y weakTest
    rw [particleDivergence_smul (hb.differentiable le_rfl V) (hX.differentiable le_rfl V)]
    rw [show particleGradient b i V = 0 from passive_gradient e a j V,
      inner_zero_left,add_zero,real_inner_smul_right,← mul_add,mul_assoc]
    rfl
  change (∫ V, a (passive e V) * weakTest P A X i V) = 0
  simp_rw [he]
  refine Skew.ibp (Skew.weak_compact ha hi i) hy
    (hx.congr (ae_of_all _ he)) (hr.congr ?_)
  filter_upwards with V
  unfold Y
  rw [real_inner_smul_right,mul_assoc]

end FengWangKac.Sharp.DualFlux.Split
