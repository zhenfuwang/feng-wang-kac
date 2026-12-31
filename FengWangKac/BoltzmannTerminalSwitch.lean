import FengWangKac.BoltzmannTerminalSlice

/-! # Changing the product reference on a short final interval -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Terminal
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}

theorem enclosed (hf : Base f a d) (hg : RegularSlice g a m L) :
    Enclosed f g a (min d m) (L / d) := by
  have hd := hf.floor
  have hL := hg.bound_pos
  refine ⟨hg.continuous.aestronglyMeasurable,fun v => ?_,fun v => ?_⟩
  · rw [hg.factor v]
    exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (hg.lower v))
      ((thermal_density hf.temp 0).pos v).le
  rw [hg.factor v]
  refine (mul_le_mul_of_nonneg_left (hg.upper v) ((thermal_density hf.temp 0).pos v).le).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hf.le v)
    (div_nonneg hL.le hd.le))
  field_simp

theorem Base.min (hf : Base f a d) (hm : 0 < m) : Base f a (min d m) :=
  ⟨hf.positive,hf.temp,lt_min hf.floor hm,fun v => (min_le_left _ _).trans (hf.lower v),hf.finite⟩

theorem quotient_change (hf : Base f a d) (hh : Base h a d) (hg : RegularSlice g a m L) :
    (∫ v, g v ^ 2 / f v) ≤ (∫ v, g v ^ 2 / h v) + (L/d)^2 * velocityL1 f h := by
  have hi := (enclosed hf hg).sq_int (hf.min hg.floor)
  have hj := (enclosed hh hg).sq_int (hh.min hg.floor)
  have hk : Integrable (fun v => |f v - h v|) := (hf.positive.integrable.sub hh.positive.integrable).abs
  rw [velocityL1,← integral_const_mul,← integral_add hj (hk.const_mul ((L/d)^2))]
  refine integral_mono hi (hj.add'' (hk.const_mul _)) (fun v => ?_)
  have hp := hf.positive.pos v
  have hq := hh.positive.pos v
  have he : g v ^ 2 / f v - g v ^ 2 / h v =
      (g v / f v * (g v / h v)) * (h v - f v) := by field_simp
  apply sub_le_iff_le_add'.mp
  rw [he,abs_sub_comm]
  have hu := (div_le_iff₀ hp).mpr ((enclosed hf hg).upper v)
  have hv := (div_le_iff₀ hq).mpr ((enclosed hh hg).upper v)
  have hz := (hg.density.pos v).le
  exact (mul_le_mul_of_nonneg_left (le_abs_self _)
    (mul_nonneg (div_nonneg hz hp.le) (div_nonneg hz hq.le))).trans
      (mul_le_mul_of_nonneg_right ((mul_le_mul hu hv (div_nonneg hz hq.le)
        (div_nonneg hg.bound_pos.le hf.floor.le)).trans_eq (sq _).symm) (abs_nonneg _))

theorem product_switch (hf : Base f a d) (hg : RegularSlice g a m L) (hn : 0 < n)
    (hF : EntropyPair F (tensorDensity g)) :
    EntropyPair F (tensorDensity f) ∧
      normalizedEntropy F (tensorDensity f) ≤ 2 * normalizedEntropy F (tensorDensity g) +
        log (∫ v, g v ^ 2 / f v) := by
  have he : renyiIntegrand 1 g f = (fun v => g v ^ 2 / f v) := by
    funext v
    rw [renyiIntegrand,one_mul,exp_log (div_pos (hg.density.pos v) (hf.positive.pos v)),
      sq,mul_div_assoc]
  have hi : Integrable (renyiIntegrand 1 g f) := by
    rw [he]
    exact (enclosed hf hg).sq_int (hf.min hg.floor)
  simpa only [renyiDivergence,renyiMoment,he,div_one,one_add_one_eq_two] using
    entropy_change_of_reference hn zero_lt_one hg.density hf.positive hi hF

end Continuation.Terminal
end FengWangKac.Boltzmann
