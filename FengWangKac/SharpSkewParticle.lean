import FengWangKac.SharpSkewParticleMoment

/-! # The skew contraction vanishes for the joint particle density -/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Skew
open DualFlux

variable {N : ℕ} {f g ψ : Velocity → ℝ} {φ : Velocity → Velocity}
  {P R : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {G H l L : ℝ} {μ : Measure Velocity}

variable {p M D : ℝ} {r : ℕ}

def correction (u : Velocity) (φ : Velocity → Velocity) (A : Configuration N → Configuration N)
    (V : Configuration N) (i j : Fin N) :=
  contraction φ (V i) (V j-u) (A V i)

theorem label_small (h : Frame l L G H p M r f P R A) (t : Observable P f g φ D)
    (hb : Integrable (fun v => bracket v^8 * g v)) {b : ℕ} (h₀ : b ≤ 8) (i : Fin N) :
    Integrable (fun V => bracket (V i)^b * P V) := by
  have hm : Continuous bracket := by unfold bracket; fun_prop
  exact (First.label_moment h.positive h.int h.pair.nonneg h.symm t.marginal
    (hm.pow b).measurable (bracket_small_power h₀ t.int t.pos hb) i).1

theorem particle_zero (h : Frame l L G H p M r f P R A) (t : Observable P f g φ D)
    (hψ : ContDiff ℝ ∞ ψ) (he : gradient ψ = φ)
    (hb : Integrable (fun v => bracket v^8 * g v)) (u : Velocity)
    {i j : Fin N} (hij : i ≠ j) :
    Integrable (fun V => correction u φ A V i j * P V) ∧
    (∫ V, correction u φ A V i j * P V) = 0 := by
  subst φ
  obtain ⟨hm,hs⟩ := absolute_score_sq h.flux i h.int h.pair.nonneg h.meas (h.fisher i)
    (label_small h t hb (by decide : 2 ≤ 8) i)
  let w (V : Configuration N) := V j - u
  have hw : ContDiff ℝ 1 w := (contDiff_apply ℝ Velocity j).sub contDiff_const
  have hu (V : Configuration N) (v) : w (Function.update V i v) = w V :=
    congrArg (· - u) (Function.update_of_ne hij.symm _ _)
  have hx := (First.label_moment h.positive h.int h.pair.nonneg h.symm t.marginal
    (t.cont.norm.pow 4).measurable t.fourth i).1
  have hy := shifted_fourth (measurable_pi_apply j) h.int h.pair.nonneg
    (label_small h t hb (by decide : 4 ≤ 8) j) u
  have ht := contraction_integrable t.cont (measurable_pi_apply i) hw.continuous.measurable
    hm h.int hx hy hs
  have hr := radial_integrable t.cont (measurable_pi_apply i) hw.continuous.measurable h.int hx hy
  exact ⟨ht,contraction_zero (weak_compact h.weak h.int i) hψ w hw hu ht hr⟩

theorem total_zero {T : Configuration N → Fin N → Fin N → ℝ}
    (h : ∀ i j, i ≠ j → Integrable (fun V => T V i j * P V) ∧
      (∫ V, T V i j * P V) = 0) :
    Integrable (fun V => totalPairs (T V) * P V) ∧ (∫ V, totalPairs (T V) * P V) = 0 := by
  have ht (i : Fin N) (j : Fin N) (hj : j ∈ univ.erase i) := h i j (mem_erase.mp hj).1.symm
  have hi (i : Fin N) := integrable_finset_sum (univ.erase i) fun j hj => (ht i j hj).1
  simp only [totalPairs,div_mul_eq_mul_div,sum_mul]
  refine ⟨(integrable_finset_sum _ fun i _ => hi i).div_const _,?_⟩
  rw [integral_div,integral_finset_sum _ fun i _ => hi i,sum_eq_zero,zero_div]
  intro i _
  rw [integral_finset_sum _ fun j hj => (ht i j hj).1]
  exact sum_eq_zero fun j hj => (ht i j hj).2

end FengWangKac.Sharp.Skew
