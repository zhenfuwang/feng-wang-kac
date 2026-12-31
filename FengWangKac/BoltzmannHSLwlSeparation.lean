import FengWangKac.BoltzmannHSLwlHardy

/-! # Uniform sharp close-pair estimates for the full Kac dynamics -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

open MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ} {i j : Fin n} {V W : Configuration n} {p : Pair} {σ e d : Direction}
variable {F G H : Configuration n → ℝ} {x y z : State n} {C : Set (State n)}
variable {b : Angular} {γ ε δ Λ c h s t a r M K L : ℝ}

variable {τ u ν₀ l D : ℝ} {β : ℝ → ℝ}
variable {f g q : C(Direction, ℝ)} {R : Orthogonal}

variable {P : ℝ → SphereOperator} {ξ η v w u₀ : Velocity}
variable {A : Velocity →L[ℝ] Velocity} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {α β₀ : ℝ} {π₀ : Equiv.Perm (Fin n)}

open LongTime Sharp.Lower

variable {C₀ A₀ : ℝ} {f₀ : Velocity → ℝ}

theorem pair_hardy (hf : LogSlice f₀ c C₀ a A₀ L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) (hn : 2 ≤ n) (ht : 0 ≤ t) :
    PairHardy (particles hf hb.folded hγ n t) (Fisher.information f₀) := by
  intro i j hij
  have hh := physical hf hb hν hγ hg hd n ht
  have hl := LongTime.law hf hb.folded hγ hn ht
  have hI : 0 ≤ Fisher.information f₀ := by
    rw [← Fisher.LocalCap.fisherAt_integral hf]
    exact integral_nonneg (Fisher.LocalCap.fisherAt_pos hf.density)
  simpa only [add_zero,inverse,inv_pow,mul_comm,Real.sq_sqrt hI] using
    separated hl.integrable (hl.bounds.mono fun _ hw => hw.1) hh hij 0

theorem close_pairs (hf : LogSlice f₀ c C₀ a A₀ L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) (hn : 2 ≤ n) (ht : 0 ≤ t)
    (hij : i ≠ j) (r : ℝ) :
    (∫ V in {V : Configuration n | ‖V i - V j‖ ≤ r}, particles hf hb.folded hγ n t V) ≤
      r^2 * Fisher.information f₀ := by
  let S := {V : Configuration n | ‖V i - V j‖ ≤ r}
  have hs : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  have hl := LongTime.law hf hb.folded hγ hn ht
  obtain ⟨hi,hb'⟩ := pair_hardy hf hb hν hγ hg hd hn ht i j hij
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb' (sq_nonneg r))
  rw [← integral_const_mul,← integral_indicator hs]
  refine integral_mono_ae (hl.integrable.indicator hs) (hi.const_mul _) ?_
  filter_upwards [hl.bounds,ae_velocities_ne hij] with V hv hV
  rw [Set.indicator_apply]
  split_ifs with h
  · change ‖V i - V j‖ ≤ r at h
    rw [mul_left_comm]
    have h₀ := norm_pos_iff.mpr (sub_ne_zero.mpr hV)
    have he : 1 ≤ r^2 * inverse (V i) (V j) ^ 2 := by
      rw [inverse,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
      exact pow_le_pow_left₀ h₀.le h 2
    exact le_mul_of_one_le_right hv.1 he
  exact mul_nonneg (sq_nonneg _) (mul_nonneg hv.1 (sq_nonneg _))

end ParticleFI
end FengWangKac.Boltzmann
