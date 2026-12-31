import FengWangKac.BoltzmannHSLGate
import FengWangKac.BoltzmannHSEStrip

/-! # Uniform mass at separated velocities -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HSL

variable {v w x y z p h d v₀ y₀ x₀ : Velocity} {e σ : Direction} {f g ψ : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {A B C D E K L M R T a b c m r s t δ ε ρ τ η : ℝ}


def far (v : Velocity) (δ : ℝ) := {w : Velocity | 8*δ ≤ ‖v-w‖}

theorem far_meas (v : Velocity) (δ : ℝ) : MeasurableSet (far v δ) :=
  measurableSet_le measurable_const (measurable_const.sub measurable_id).norm

structure Dispersed (f : Velocity → ℝ) (B δ : ℝ) : Prop extends Piece f B where
  mass : 3/4 ≤ ∫ x, f x
  farMass : ∀ v, 1/2 ≤ ∫ x in far v δ, f x

theorem radial_mass (hf : KineticBound f E) (hp : Piece (radialPart f B) B)
    (hB : 0 < B) (hb : 4*E ≤ B^2) :
    3/4 ≤ ∫ x, radialPart f B x := by
  have hi := hf.density_int.const_mul (B^2)
  have hj := hp.integrable.const_mul (B^2)
  have hw (x : Velocity) : B^2*f x ≤ B^2 * radialPart f B x + f x * ‖x‖^2 := by
    by_cases hx : x ∈ closedBall (0:Velocity) B
    · rw [radialPart,indicator_of_mem hx]
      exact le_add_of_nonneg_right (mul_nonneg (hf.nonneg x) (sq_nonneg _))
    have hx' : B < ‖x‖ := by simpa using hx
    rw [radialPart,indicator_of_notMem hx,mul_zero,zero_add,mul_comm]
    exact mul_le_mul_of_nonneg_left (by gcongr) (hf.nonneg _)
  have he := integral_mono hi (hj.add'' hf.integrable) hw
  rw [integral_const_mul,hf.mass,integral_add hj hf.integrable,integral_const_mul] at he
  refine le_of_mul_le_mul_left ?_ (sq_pos_of_pos hB)
  linarith [hf.energy]

theorem far_mass (hf : Piece f B) (hb : ∀ x, f x ≤ C) (hm : 3/4 ≤ ∫ x, f x)
    (hd : 0 < δ) (hs : (π*4/3)*(8*δ)^3*C ≤ 1/4) (v : Velocity) :
    1/2 ≤ ∫ x in far v δ, f x := by
  let S := closedBall v (8*δ)
  have hi : IntegrableOn (fun _ => C) S volume :=
    integrableOn_const (isCompact_closedBall _ _).measure_ne_top
  have hl : (∫ x in S, f x) ≤ 1/4 := by
    refine (integral_mono hf.integrable.integrableOn hi hb).trans ?_
    rw [setIntegral_const,smul_eq_mul,volume_velocity_ball _ (by positivity)]
    exact hs
  have ht : 1/2 ≤ ∫ x in Sᶜ, f x := by
    rw [setIntegral_compl measurableSet_closedBall hf.integrable]
    linarith
  refine ht.trans (setIntegral_mono_set hf.integrable.integrableOn
    (ae_of_all _ hf.nonneg) (ae_of_all _ fun x hx => ?_))
  change x ∉ closedBall v (8*δ) at hx
  change 8*δ ≤ ‖v-x‖
  rw [mem_closedBall,dist_eq_norm,norm_sub_rev] at hx
  exact (lt_of_not_ge hx).le

theorem small_radius (C : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ (π*4/3)*(8*δ)^3*C ≤ 1/4 := by
  have ht : Continuous (fun t : ℝ => (π*4/3)*(8*t)^3*C) := by fun_prop
  have he : ∀ᶠ t : ℝ in 𝓝 0, (π*4/3)*(8*t)^3*C < 1/4 :=
    ht.continuousAt.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨d,hd,h⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨min 1 (d/2),by positivity,min_le_left _ _,le_of_lt (h ?_)⟩
  rw [dist_zero_right,Real.norm_of_nonneg (by positivity)]
  exact (min_le_right _ _).trans_lt (by linarith)

theorem uniform_dispersion (C E : ℝ) :
    ∃ B δ : ℝ, 1 ≤ B ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ f : Velocity → ℝ, Measurable f → KineticBound f E → 0 < C →
        (∀ x, f x ≤ C) → Dispersed (radialPart f B) B δ := by
  let B := 1 + √(4*E)
  have hB : 1 ≤ B := le_add_of_nonneg_right (sqrt_nonneg _)
  have hb : 4*E ≤ B^2 := by
    exact (Real.sqrt_le_iff.mp (show √(4*E) ≤ B from le_add_of_nonneg_left
      (by norm_num))).2
  obtain ⟨δ,hd,hu,hs⟩ := small_radius C
  refine ⟨B,δ,hB,hd,hu,fun f hm hf hc hu' => ?_⟩
  have hp := piece_radial hm hf.nonneg hc.le hu' B
  have hv := radial_mass hf hp (by linarith) hb
  exact ⟨hp,hv,far_mass hp (fun x => (indicator_le_self' (fun _ _ => hf.nonneg _) _).trans
    (hu' x)) hv hd hs⟩

theorem dispersion (hu : HSE.Strip u T C a E) (hs : s ∈ Icc 0 T) :
    ∀ x, u s x ≤ C := by
  intro x
  refine (hu.upper _ hs x).trans ?_
  have ha := hu.decay
  rw [bell]
  exact mul_le_of_le_one_right hu.upper_pos.le
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)))

end HSL
end FengWangKac.Boltzmann
