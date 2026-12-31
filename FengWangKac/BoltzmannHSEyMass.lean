import FengWangKac.BoltzmannCriticalPeaks
import FengWangKac.BoltzmannOutwardBall

/-! # Mass concentration at the cubic scaling -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Critical
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}

def geo (L : ℝ) := π * 4 / 3 * L^3

theorem geo_pos (hL : 0 < L) : 0 < geo L := by unfold geo; positivity

theorem cubic_split (hx : 0 ≤ x) (hr : 0 < r) (hκ : 0 < κ) :
    x ≤ (r/κ)^2 * x^3 + κ/r := by
  rcases le_total x (κ/r) with h|h
  · exact h.trans (le_add_of_nonneg_left (by positivity))
  have hh : 1 ≤ r/κ*x := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hκ]
    linarith only [(div_le_iff₀ hr).mp h]
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  linarith only [mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 2) hh) hx]

theorem mass_in_ball {S : Set Velocity} (hf : PositiveDensity f)
    (hi : Integrable (fun w => f w^3)) (hL : 0 < L) (hr : 0 < r) (hκ : 0 < κ)
    (hs : S ⊆ closedBall v (L*r)) :
    (∫ w in S, f w) ≤ (r/κ)^2 * (∫ w in S, f w^3) + κ * geo L * r^2 := by
  have hfi : volume S ≠ ⊤ := (measure_mono hs).trans_lt measure_closedBall_lt_top |>.ne
  have hc : IntegrableOn (fun _ : Velocity => κ/r) S := integrableOn_const hfi
  have hp : IntegrableOn (fun w => (r/κ)^2 * f w^3) S :=
    hi.integrableOn.const_mul _
  have hh := integral_mono hf.integrable.integrableOn (hp.add hc)
    (fun w => cubic_split (hf.pos w).le hr hκ)
  simp only [Pi.add_apply] at hh
  rw [integral_add hp hc,integral_const_mul,setIntegral_const,smul_eq_mul] at hh
  refine hh.trans (add_le_add le_rfl ?_)
  have hm := measureReal_mono (μ := volume) hs measure_closedBall_lt_top.ne
  rw [volume_velocity_ball _ (mul_pos hL hr).le] at hm
  refine (mul_le_mul_of_nonneg_right hm (div_pos hκ hr).le).trans_eq ?_
  unfold geo
  field_simp

theorem mass_upper (hf : PositiveDensity f) (hB : Expected volume (fun w => f w^3) B)
    (hL : 0 < L) (hr : 0 < r) (v : Velocity) :
    (∫ w in closedBall v (L*r), f w) ≤ (B + geo L)*r^2 := by
  refine (mass_in_ball hf hB.integrable hL hr zero_lt_one (v := v) (Subset.refl _)).trans ?_
  have hh := (setIntegral_le_integral (s := closedBall v (L*r)) hB.integrable
    (ae_of_all _ (fun w => (pow_pos (hf.pos w) 3).le))).trans hB.le
  rw [div_one,one_mul,add_mul,mul_comm B]
  exact add_le_add (mul_le_mul_of_nonneg_left hh (sq_nonneg r)) le_rfl

end FengWangKac.Boltzmann.Continuation.Critical
