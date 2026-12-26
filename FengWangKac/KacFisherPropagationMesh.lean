import FengWangKac.KacFisherPropagationControl
import FengWangKac.KacFisherPropagationResidual

/-!
# The weak particle equation on the mesh

The tested equation after any number of steps has three explicit
errors. Their sources are polynomial replacement, the time step and
the singular kernel. All constants are independent of the orbit.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac.KacFisherPropagation

variable {N : ℕ} {D : Set (Configuration N)} {s h ε : ℝ} {F G W φ : Configuration N → ℝ}
  {P : ℕ → Configuration N → ℝ}

def observe (φ W F : Configuration N → ℝ) := ∫ V, φ V * (W V * F V)

theorem observe_error (hw : AllWeights W) (hd : Function.support W ⊆ D)
    (hφ : Continuous φ) (hf : Continuous F) (hr : Replaces D ε F G) :
    |observe φ W G - observe φ W F| ≤ ε * (∫ V, |φ V| * W V) := by
  have hg := (configuration_smooth hr.polynomial).continuous
  have hi (A : Configuration N → ℝ) (ha : Continuous A) :
      Integrable (fun V => φ V * (W V * A V)) :=
    (hφ.mul (hw.1.mul ha)).integrable_of_hasCompactSupport (hw.2.1.mul_right.mul_left)
  have hj : Integrable (fun V => |φ V| * W V) :=
    (hφ.abs.mul hw.1).integrable_of_hasCompactSupport hw.2.1.mul_left
  rw [observe,observe,← integral_sub (hi G hg) (hi F hf),← Real.norm_eq_abs,← integral_const_mul]
  refine norm_integral_le_of_norm_le (hj.const_mul _) (ae_of_all _ fun V => ?_)
  by_cases hz : W V = 0
  · simp [hz]
  rw [← mul_sub,← mul_sub,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (hw.2.2.1 V),
    ← mul_assoc,mul_comm ε]
  exact mul_le_mul_of_nonneg_left (hr.density V (hd hz)) (mul_nonneg (abs_nonneg _) (hw.2.2.1 V))

theorem mesh_error [NeZero N] (hs : 0 < s) (hw : AllWeights W)
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    ∃ C > (0:ℝ), ∀ {h ε A B : ℝ} {F : Configuration N → ℝ}
      {D : Set (Configuration N)} {P : ℕ → Configuration N → ℝ}, 0 ≤ h →
      Continuous F → Function.support W ⊆ D → Iteration D s h ε F P →
      ∀ m : ℕ, (∀ k < m, ∀ V, |W V * P k V| ≤ A) → (∀ k < m, average W (P k) ≤ B) →
        |observe φ W (P m) - observe φ W F -
          h * ∑ k ∈ Finset.range m, observe (kacGenerator φ) W (P k)| ≤
          ((m:ℝ)+1) * (ε * ∫ V, |φ V| * W V) +
          m * (C * h^2 * B + h * (A * generatorError s φ)) := by
  obtain ⟨C,hC,he⟩ := one_step_error hs hw hφ hk
  refine ⟨C,hC,?_⟩
  intro h ε A B F D P hh hf hd it m
  induction m with
  | zero =>
    intro _ _
    simpa using observe_error hw hd hφ.continuous hf it.initial
  | succ m ih =>
    intro ha hb
    have hi := ih (fun k hk => ha k (Nat.lt_succ_of_lt hk))
      (fun k hk => hb k (Nat.lt_succ_of_lt hk))
    obtain ⟨U,hu,hr⟩ := it.step m
    have hr' := observe_error hw hd hφ.continuous (mix_smooth hu.smooth).continuous hr
    have hstep : |observe φ W (mix U) - observe φ W (P m) -
        h * observe (kacGenerator φ) W (P m)| ≤ C * h^2 * B + h * (A * generatorError s φ) :=
      (he hh (it.smooth m) (ha m m.lt_succ_self) hu).trans (add_le_add
        (mul_le_mul_of_nonneg_left (hb m m.lt_succ_self) (by positivity)) le_rfl)
    rw [Finset.sum_range_succ]
    have htri {x y z a b c : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) (hz : |z| ≤ c) :
        |x + y + z| ≤ a + b + c :=
      (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hx hy)) hz)
    refine le_trans (le_of_eq ?_) ((htri hr' hstep hi).trans_eq ?_)
    · congr 1
      ring
    · push_cast
      ring

end FengWangKac.KacFisherPropagation
