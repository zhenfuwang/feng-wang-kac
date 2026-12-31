import FengWangKac.BoltzmannHSUanMass
import FengWangKac.BoltzmannMorreyLoss

/-! # A local first-order collision estimate using only first moments of Fisher energy -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}

def localRate (γ δ : ℝ) (v : Velocity) := close δ v * ‖v‖^γ

theorem localRate_nn (γ δ : ℝ) (v : Velocity) : 0 ≤ localRate γ δ v :=
  mul_nonneg (close_nn _ _) (Real.rpow_nonneg (norm_nonneg _) _)

theorem localRate_meas (γ δ : ℝ) : Measurable (localRate γ δ) :=
  (close_meas _).mul (measurable_norm.pow_const _)

theorem localRate_control (hγ : VerySoft γ) (hd : 0 < δ) :
    Expected volume (localRate γ δ) (δ^(γ+3)*Morrey.price γ) := by
  have ht : δ^(γ+3) = δ^γ * δ^3 := by
    rw [Real.rpow_add hd,show (3:ℝ) = (↑(3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  rw [ht,mul_assoc]
  refine ((Morrey.scaled_price hγ hd).scale (Real.rpow_nonneg hd.le γ)).mono
    (localRate_meas _ _) (localRate_nn _ _) ?_
  intro v
  rw [localRate,close]
  split_ifs with hv
  · simpa only [one_mul,mul_one] using
      Morrey.local_loss hd (le_refl (1:ℝ)) hv γ
  rw [zero_mul]
  exact mul_nonneg (Real.rpow_nonneg hd.le _) (localPower_nonneg _ _)

theorem localRate_partner (hh : Density h) (hg : Measurable g)
    (hn : ∀ v, g v ∈ Icc (0:ℝ) B) (hγ : VerySoft γ) (hd : 0 < δ) :
    Expected volume (fun p : Pair => localRate γ δ (relative p)*(g p.1*h p.1))
      ((δ^(γ+3)*Morrey.price γ)*B) := by
  have hB := (hn 0).1.trans (hn 0).2
  have hi : Expected volume h 1 := ⟨hh.integrable,hh.mass.le⟩
  have hv := (hi.scale hB).trans (le_of_eq (mul_one B))
  have hr := localRate_control hγ hd
  have hp := (integral_nonneg (μ := volume) (localRate_nn _ _)).trans hr.le
  rw [Measure.volume_eq_prod]
  refine Temporal.joint (((localRate_meas _ _).comp
    (show Measurable relative by unfold relative; fun_prop)).mul
      ((hg.comp measurable_fst).mul (hh.measurable.comp measurable_fst)))
    (fun p => mul_nonneg (localRate_nn _ _ _)
      (mul_nonneg (hn _).1 (hh.nonneg _))) (hv.scale hp) (ae_of_all _ fun v => ?_)
  have he : Expected volume (fun w => localRate γ δ (v-w)) (δ^(γ+3)*Morrey.price γ) :=
    ⟨(integrable_comp_sub_left _ v).mpr hr.integrable,
      (integral_sub_left_eq_self _ volume v).trans_le hr.le⟩
  have hx := he.scale (mul_nonneg (hn v).1 (hh.nonneg v))
  simp only [mul_comm (g v * h v)] at hx
  exact hx.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hn v).2 (hh.nonneg v)) hp)

theorem linear_or_cube (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) :
    x ≤ y + (y^2)⁻¹*x^3 := by
  rcases le_total x y with h|h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  refine le_add_of_nonneg_of_le hy.le ?_
  rw [le_inv_mul_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy.le h 2) hx).trans_eq (by ring)

theorem radial_scalar (hγ : VerySoft γ) {δ : ℝ} (hd : 0 < δ) (hy : 0 < y)
    (hx : 0 ≤ x) (v : Velocity) :
    ‖v‖^γ * (close δ v * (‖v‖*x)) ≤
      y*localRate γ δ v + δ^(γ+3)*(y^2)⁻¹*(close δ v*x^3) := by
  rw [localRate,close]
  split_ifs with ht
  · simp only [one_mul]
    have hh := mul_le_mul_of_nonneg_left (linear_or_cube _ _
      (mul_nonneg (norm_nonneg v) hx) hy) (Real.rpow_nonneg (norm_nonneg v) γ)
    have he : ‖v‖^γ * ‖v‖^3 ≤ δ^(γ+3) := by
      rcases (norm_nonneg v).eq_or_lt with hz|hz
      · rw [← hz,zero_pow (by decide : (3:ℕ) ≠ 0),mul_zero]; positivity
      have h := Real.rpow_le_rpow hz.le ht.le (by linarith [hγ.1] : 0 ≤ γ+3)
      rw [Real.rpow_add hz,show (3:ℝ) = (↑(3:ℕ):ℝ) by norm_num,Real.rpow_natCast] at h
      exact h
    refine hh.trans ?_
    rw [mul_pow]
    linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ (y^2)⁻¹*x^3 by positivity)]
  simp

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
