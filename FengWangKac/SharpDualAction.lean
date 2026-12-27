import FengWangKac.SharpDualFrame

/-! # Comparison of the full score action for fields with equal affine moments -/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace
namespace FengWangKac.Sharp.DualFlux
open Rosenthal Ghost Split

variable {N n m r : ℕ} {l L G H p M B D : ℝ} {f g : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A C F : Configuration N → Configuration N}
  {φ : Velocity → Velocity} {e : Split N n m} {q : Configuration n → AffineMode}

structure ActionBound (P : Configuration N → ℝ) (S C : Configuration N → Configuration N)
    (B : ℝ) : Prop where
  int : Integrable (fun V => pairing (S V) (C V) * P V)
  bound : |∫ V, pairing (S V) (C V) * P V| ≤ B

theorem ActionBound.mono {S : Configuration N → Configuration N}
    (h : ActionBound P S C B) (hb : B ≤ D) : ActionBound P S C D :=
  ⟨h.int,h.bound.trans hb⟩

theorem ActionBound.add {S : Configuration N → Configuration N}
    (h : ActionBound P S C B) (k : ActionBound P S F D) :
    ActionBound P S (C+F) (B+D) := by
  have he (V) : pairing (S V) ((C+F) V) * P V =
      pairing (S V) (C V) * P V + pairing (S V) (F V) * P V := by
    simp only [pairing,Pi.add_apply,inner_add_right,sum_add_distrib,add_mul]
  constructor
  · simp_rw [he]
    exact h.int.add'' k.int
  · simp_rw [he]
    rw [integral_add h.int k.int]
    exact (abs_add_le _ _).trans (add_le_add h.bound k.bound)

theorem modeSum_add (V X Y : Configuration N) :
    modeSum V (X+Y) = modeSum V X + modeSum V Y := by
  simp only [modeSum,Pi.add_apply,map_add,sum_add_distrib]

theorem Frame.compare {Z : ℝ} (h : Frame l L G H p M r f P R A)
    (hc : ExpenseBound (h.profile.toPositiveDensity.law : Measure Velocity) R (2-p) C B)
    (hf : ExpenseBound (h.profile.toPositiveDensity.law : Measure Velocity) R (2-p) F D)
    (he : ∀ᵐ V ∂law (h.profile.toPositiveDensity.law : Measure Velocity) N,
      modeSum V (C V) = modeSum V (F V))
    (ht : ActionBound P (shiftScore f A) F Z) :
    ActionBound P (shiftScore f A) C
      (√(56 * First.loss P f (shiftScore f A) p * (B+D)) + Z) := by
  let S := shiftScore f A
  obtain ⟨hi,hb⟩ := h.ratio.compare h.positive h.exponent.le h.meas hc.meas hf.meas h.diss
    (h.ell_pos.and he) hc.int hf.int
  have hx := hb.trans (mul_le_mul_of_nonneg_left (add_le_add hc.bound hf.bound)
    (mul_nonneg (by norm_num) (First.loss_nonneg h.pair S p)))
  have hu (V) : pairing (S V) (C V) * P V =
      difference S C F V * P V + pairing (S V) (F V) * P V := by
    rw [difference,sub_mul,sub_add_cancel]
  change ActionBound P S C _
  constructor
  · simp_rw [hu]
    exact hi.add'' ht.int
  · simp_rw [hu]
    rw [integral_add hi ht.int]
    exact (abs_add_le _ _).trans
      (add_le_add (le_sqrt_of_sq_le (by rw [sq_abs]; exact hx)) ht.bound)

theorem Frame.compensator_action (h : Frame l L G H p M r f P R A)
    (hb : GroupBound e (h.profile.toPositiveDensity.law : Measure Velocity)
      R (2-p) f q B) (hm : N/3 ≤ m)
    (hq : Integrable (fun V => ‖q (passive e V)‖^4 * P V)) :
    ActionBound P (shiftScore f A) (compensator e 0 q) (4 * √(M * B)) :=
  ⟨(h.compensate hb hm hq).1,(h.compensate hb hm hq).2⟩

end FengWangKac.Sharp.DualFlux
