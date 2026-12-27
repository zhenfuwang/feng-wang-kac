import FengWangKac.BoltzmannAverageIntegral
import FengWangKac.BoltzmannAdditiveScale
import FengWangKac.BoltzmannDoubleStat

/-! # Exponential moments of additive double differences -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
variable {G : Set (Fin n → α)} {H : α × α → ℝ} {g : α → ℝ}

theorem ExpWeight.tilt_average (h : ExpWeight μ g a A) (hN : 2 ≤ N) :
    let b := tilt N (additiveScale a A)
    let F := fun z : Copies N α => avg (fun x => doubleTilt g b x z)
    Integrable F (doubleLaw μ N) ∧ (∫ z, F z ∂doubleLaw μ N) ≤ exp (1/2) := by
  intro b F
  obtain ⟨hb,hc,hr,hr'⟩ := additive_scale h.pos h.bound_nonneg hN
  obtain ⟨hi,he⟩ := integral_avg (F := doubleTilt g b)
    (fun x : Mask N => (h.double_tilt x hb hc).1)
  exact ⟨hi,he.le.trans ((avg_mono (fun x => (h.double_tilt x hb hc).2)).trans
    (spin_square (mul_nonneg zero_le_two hr) hr'))⟩

theorem additive_double (hc : Centered μ H) (hN : 2 ≤ N) (h : ExpWeight μ g a A)
    (hb : ∀ x y, |H (x,y)| ≤ g x + g y) :
    let f := fun z : Copies N α => exp (additiveScale a A * |doubleStat N H z|)
    Integrable f (doubleLaw μ N) ∧ (∫ z, f z ∂doubleLaw μ N) ≤ 2 * exp (1/2) := by
  intro f
  obtain ⟨hu,he⟩ := h.tilt_average hN
  have hm : Measurable f := by
    have := hc.doubleStat_meas (n := N) (N := N)
    unfold f
    fun_prop
  obtain ⟨hi,hv⟩ := exchange_majorant hm (fun _ => (exp_pos _).le) (hu.const_mul 2)
    (fun z => additive_swap hN h.nonneg hb z (additiveScale_pos h.pos h.bound_nonneg).le)
  refine ⟨hi,hv.trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left he zero_le_two

end FengWangKac.Boltzmann.Sums
