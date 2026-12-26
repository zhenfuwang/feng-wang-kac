import FengWangKac.Coercivity

/-!
# Weighted macroscopic moments and the two regions

Definitions 5.1 and 5.3 of Feng and Wang. We use the maximum norm on
the thirteen scalar coordinates of the mass, momentum, and second moment.
The two thresholds leave an overlap for the smooth partition of unity.
-/

noncomputable section
open MeasureTheory Finset Metric

namespace FengWangKac

variable {N : ℕ}

/-- One mass, three momenta and nine entries of the second moment tensor. -/
abbrev MacroIndex := Unit ⊕ Fin 3 ⊕ (Fin 3 × Fin 3)
abbrev MacroMoments := MacroIndex → ℝ

/-- The components of ζ in Definition 5.1. -/
def macroObservable : MacroIndex → Velocity → ℝ
  | .inl _ => fun v => weight v
  | .inr (.inl i) => fun v => weight v * v i
  | .inr (.inr (i,j)) => fun v => weight v * v i * v j

def macroMass (z : MacroMoments) : ℝ := z (.inl ())
def macroMomentum (z : MacroMoments) (i : Fin 3) : ℝ := z (.inr (.inl i))
def macroSecond (z : MacroMoments) (i j : Fin 3) : ℝ := z (.inr (.inr (i,j)))

/-- The empirical average of ζ. -/
def macroEmpirical (V : Configuration N) : MacroMoments :=
  fun a => (∑ i, macroObservable a (V i)) / N

/-- The limiting expectation of ζ. -/
def macroMean (f : Velocity → ℝ) : MacroMoments :=
  fun a => ∫ v, macroObservable a v * f v

theorem continuous_weight : Continuous weight := by
  have h : Continuous bracket := by unfold bracket; fun_prop
  exact (h.pow 3).inv₀ (fun v => pow_ne_zero _ (bracket_pos v).ne')

theorem continuous_macroObservable (a : MacroIndex) : Continuous (macroObservable a) := by
  rcases a with _ | i | ⟨i,j⟩
  · exact continuous_weight
  · exact continuous_weight.mul (PiLp.continuous_apply 2 _ i)
  · exact (continuous_weight.mul (PiLp.continuous_apply 2 _ i)).mul (PiLp.continuous_apply 2 _ j)

theorem abs_macroObservable_le (a : MacroIndex) (v : Velocity) :
    |macroObservable a v| ≤ 1 := by
  have hb : 1 ≤ bracket v :=
    le_of_sq_le_sq (by rw [bracket_sq]; simp) (bracket_pos v).le
  have hc (i : Fin 3) : |v i| ≤ bracket v := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le v i).trans
      (le_of_sq_le_sq (by rw [bracket_sq]; simp) (bracket_pos v).le)
  have he : weight v * bracket v * bracket v * bracket v = 1 := by
    rw [weight, mul_assoc, mul_assoc, ← sq, ← pow_succ']
    exact inv_mul_cancel₀ (pow_ne_zero _ (bracket_pos v).ne')
  have hw := (weight_pos v).le
  have hb' := (bracket_pos v).le
  have h₂ : weight v * bracket v * bracket v ≤ 1 :=
    (le_mul_of_one_le_right (by positivity) hb).trans_eq he
  have h₁ : weight v * bracket v ≤ 1 := (le_mul_of_one_le_right (by positivity) hb).trans h₂
  rcases a with _ | i | ⟨i,j⟩
  · rw [macroObservable, abs_of_nonneg hw]
    exact (le_mul_of_one_le_right hw hb).trans h₁
  · rw [macroObservable, abs_mul, abs_of_nonneg hw]
    exact (mul_le_mul_of_nonneg_left (hc i) hw).trans h₁
  · rw [macroObservable, abs_mul, abs_mul, abs_of_nonneg hw]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (hc i) hw) (hc j)
      (abs_nonneg _) (mul_nonneg hw hb')).trans h₂

theorem continuous_macroEmpirical : Continuous (macroEmpirical (N := N)) := by
  exact continuous_pi fun a =>
    (continuous_finset_sum _ fun i _ =>
      (continuous_macroObservable a).comp (continuous_apply i)).div_const _

/-- The good configurations use the larger radius. -/
def goodConfigurations (f : Velocity → ℝ) (δ : ℝ) (N : ℕ) : Set (Configuration N) :=
  {V | dist (macroEmpirical V) (macroMean f) < 2 * δ}

/-- The exceptional configurations use the smaller radius. -/
def badConfigurations (f : Velocity → ℝ) (δ : ℝ) (N : ℕ) : Set (Configuration N) :=
  {V | δ ≤ dist (macroEmpirical V) (macroMean f)}

theorem good_union_bad (f : Velocity → ℝ) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    goodConfigurations f δ N ∪ badConfigurations f δ N = Set.univ := by
  apply Set.eq_univ_of_forall
  intro V
  exact (lt_or_ge (dist (macroEmpirical V) (macroMean f)) (2 * δ)).imp_right
    ((show δ ≤ 2 * δ by linarith).trans ·)

theorem mem_badConfigurations {f : Velocity → ℝ} {δ : ℝ} (hδ : 0 < δ)
    {V : Configuration N} :
    V ∈ badConfigurations f δ N ↔
      ∃ a, δ ≤ |(∑ i, macroObservable a (V i)) / N - ∫ v, macroObservable a v * f v| := by
  simp only [badConfigurations, Set.mem_setOf_eq, ← not_lt, dist_pi_lt_iff hδ,
    not_forall, Real.dist_eq, macroEmpirical, macroMean]

end FengWangKac
