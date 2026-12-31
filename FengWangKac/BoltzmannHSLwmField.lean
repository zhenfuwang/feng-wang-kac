import FengWangKac.BoltzmannHSLwlSeparation

/-! # Lifting compact marginal fields to an arbitrary set of particle labels -/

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

namespace Marginal
open LongTime KacFisherPropagation

variable {k : ℕ} {ι : Fin k ↪ Fin n} {i₀ j₀ : Fin k} {X₀ Y₀ : Configuration k}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : Configuration n → Velocity}
variable {C₀ A₀ I : ℝ} {f₀ : Velocity → ℝ}

open Sharp Sharp.First Sharp.Cross Metric

variable {Y₀' : Configuration k → Velocity}

/-- Restriction of a configuration to selected labels, preserving their ordering. -/
def select (ι : Fin k ↪ Fin n) (V : Configuration n) : Configuration k := V ∘ ι

theorem select_regular (ι : Fin k ↪ Fin n) : ContDiff ℝ ∞ (select ι) :=
  contDiff_pi.mpr fun i => contDiff_apply ℝ Velocity (ι i)

theorem select_update (ι : Fin k ↪ Fin n) (i : Fin k) (V : Configuration n) (v : Velocity) :
    select ι (Function.update V (ι i) v) = Function.update (select ι V) i v := by
  funext j
  by_cases h : j = i
  · subst j
    simp [select]
  simp only [select,Function.comp_apply,Function.update_of_ne h,Function.update_of_ne (ι.injective.ne h)]

theorem select_div (ι : Fin k ↪ Fin n) (i : Fin k) (Y : Configuration k → Velocity)
    (V : Configuration n) :
    particleDivergence (Y ∘ select ι) (ι i) V = particleDivergence Y i (select ι V) := by
  simp only [particleDivergence,particleGradient,Function.comp_apply,select_update]
  rfl

def field (ι : Fin k ↪ Fin n) (i : Fin k) (Y : Configuration k → Velocity)
    (m : ℕ) (V : Configuration n) :=
  cut m (Cross.other (ι i) V) • Y (select ι V)

theorem field_regular (ι : Fin k ↪ Fin n) (i : Fin k) (hy : ContDiff ℝ 1 Y₀') (m : ℕ) :
    ContDiff ℝ 1 (field ι i Y₀' m) :=
  (((cut_smooth m).comp (other_smooth (ι i))).of_le (by simp)).smul
    (hy.comp ((select_regular ι).of_le (by simp)))

theorem field_compact (ι : Fin k ↪ Fin n) (i : Fin k) (hk : HasCompactSupport Y₀') (m : ℕ) :
    HasCompactSupport (field ι i Y₀' m) := by
  obtain ⟨B,hB⟩ := (show IsCompact (tsupport Y₀') from hk).exists_bound_of_continuousOn
    (continuous_apply i).continuousOn
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 (√((m:ℝ) + 1 + B^2))) ?_
  intro V hV
  have hv : Y₀' (select ι V) ≠ 0 := fun he => hV (by simp [field,he])
  have hv' : Cross.other (ι i) V ≤ m + 1 := by
    by_contra! h
    have he : cut m (Cross.other (ι i) V) = 0 := smoothTransition.zero_of_nonpos (sub_nonpos.mpr h.le)
    exact hV (by simp [field,he])
  have he : FengWangKac.energy V = Cross.other (ι i) V + ‖V (ι i)‖^2 := by
    have hh := energy_update V (ι i) (V (ι i))
    simp only [Function.update_eq_self] at hh
    simp only [Cross.other,energy_update,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,add_zero]
    exact hh
  rw [mem_closedBall,dist_zero_right]
  apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
  exact (norm_sq_le_energy V).trans (he.trans_le (add_le_add hv'
    (pow_le_pow_left₀ (norm_nonneg _) (hB _ (subset_tsupport Y₀' hv)) 2)))

theorem field_div (ι : Fin k ↪ Fin n) (i : Fin k) (hy : ContDiff ℝ 1 Y₀')
    (m : ℕ) (V : Configuration n) :
    particleDivergence (field ι i Y₀' m) (ι i) V =
      cut m (Cross.other (ι i) V) * particleDivergence Y₀' i (select ι V) := by
  have hh : particleGradient (fun W => cut m (Cross.other (ι i) W)) (ι i) V = 0 := by
    simp [particleGradient,Cross.other,Function.update_idem,gradient]
  have hd := ((cut_smooth m).comp (other_smooth (ι i))).differentiable (by simp) V
  have ht := (hy.comp ((select_regular ι).of_le (by simp))).differentiable le_rfl V
  change particleDivergence (fun W => (cut m ∘ Cross.other (ι i)) W • (Y₀' ∘ select ι) W) _ _ = _
  rw [particleDivergence_smul hd ht,select_div]
  simp only [Function.comp_def,hh,inner_zero_left,add_zero,mul_comm]

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
