import FengWangKac.BoltzmannHSEaaWindow

/-! # Lower bound for a single angular window -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.LocalCap
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {v₀ v w x y z X Y Z U D' : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : Pair} {b : Angular} {W : Pair → ℝ} {S : Shell}


namespace Nested.Endpoint
variable {H J G P Q V W' I k ι : ℝ}

variable {n i j : ℕ} {θ α : ℝ}

theorem coefficient (hb : PowerAngles b β ν₀ (π/2) l D)
    (hd : 0 < δ) (ht : 0 < θ) (hx : θ ≤ 2*δ) (z : ℝ) (hz : arccos z = θ) :
    polarConstant l ν₀ * (θ/2)^2 * (θ/2)^ν₀ * b z ≤
      polarConstant (l/6) ν₀ * δ^2 * δ^ν₀ * windowLaw hb.folded hd z := by
  have hr := polarConstant_pos hb.lower_pos ν₀
  have hp : θ/2 ≤ 6*δ*part δ θ := by
    rw [part_eq hd ht.le,← mul_div_assoc,le_div_iff₀ (by positivity)]
    have hh : (θ+δ)*(θ+2*δ) ≤ (2*δ+δ)*(2*δ+2*δ) := by gcongr
    linarith only [mul_le_mul_of_nonneg_left hh ht.le]
  have hs : (θ/2)^2 ≤ 6*δ^2*part δ θ := by
    linarith only [mul_le_mul_of_nonneg_left hx ht.le,mul_le_mul_of_nonneg_left hp hd.le]
  have he : polarConstant (l/6) ν₀ = 6*polarConstant l ν₀ := by
    unfold polarConstant
    have := hb.lower_pos
    field_simp
  have h := Real.rpow_le_rpow (by positivity : 0 ≤ θ/2) (by linarith : θ/2 ≤ δ)
    hb.exponent.1.le
  have hu := b.nonneg z
  change _ ≤ polarConstant (l/6) ν₀ * δ^2 * δ^ν₀ * (part δ (arccos z)*b z)
  rw [he,hz]
  refine le_trans ?_ (le_of_eq (show polarConstant l ν₀ * (6*δ^2*part δ θ) *
    δ^ν₀ * b z = _ by ring))
  have := part_pos hd ht
  gcongr

theorem cap_kernel (hb : PowerAngles b β ν₀ (π/2) l D)
    (hd : δ ∈ Ioc (0:ℝ) (1/4)) (e : Direction) :
    ∀ᵐ d : Direction ∂surface, e ∈ HSL.cap (d:Velocity) δ →
      1 ≤ polarConstant (l/6) ν₀ * δ^2 * δ^ν₀ * windowLaw hb.folded hd.1 (dot e d) := by
  have h := (ae_restrict_iff' measurableSet_Ioc).mp (kernel_density hb)
  have h₀ : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by simp [ae_iff]
  filter_upwards [(angle_ac e).ae h,(angle_ac e).ae h₀] with d he ht
  intro hc
  have hx := (angle_chord e d).trans
    (mul_le_mul_of_nonneg_left (show ‖(e:Velocity)-(d:Velocity)‖ ≤ δ from hc) (by norm_num))
  have hh : arccos (dot e d) ∈ Ioc (0:ℝ) (π/2) :=
    ⟨lt_of_le_of_ne (arccos_nonneg _) ht.symm,by linarith [hd.2,two_le_pi]⟩
  have hi := polar_lower hb (he hh) hh (half_pos hh.1)
    (show arccos (dot e d) ≤ 2*(arccos (dot e d)/2) by linarith)
  rw [cos_arccos (abs_le.mp (abs_dot e d)).1 (abs_le.mp (abs_dot e d)).2] at hi
  exact hi.trans (coefficient hb hd.1 hh.1 hx (dot e d) rfl)

theorem average_upper {G : Directions → ℝ} (hb : PowerAngles b β ν₀ (π/2) l D)
    (hG : Measurable G) (hd : δ ∈ Ioc (0:ℝ) (1/4)) :
    (∫⁻ d, onCap δ G d ∂surface) ≤
      ENNReal.ofReal (polarConstant (l/6) ν₀ * δ^2 * δ^ν₀) * Fisher.circle (windowLaw hb.folded hd.1) G := by
  have hP := polarConstant_pos (by linarith [hb.lower_pos] : 0 < l/6) ν₀
  have hδ := hd.1
  have hd' : Measurable (fun p : Directions => dot p.1 p.2) := by unfold dot; fun_prop
  have hw := ((windowLaw hb.folded hd.1).measurable.comp hd').ennreal_ofReal.mul hG.ennreal_ofReal
  rw [onCap_integral hG,Fisher.circle,directions,
    lintegral_prod _ (show Measurable (fun p : Directions => ENNReal.ofReal
      (windowLaw hb.folded hd.1 (dot p.1 p.2)) * ENNReal.ofReal (G p)) from hw).aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun e => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [cap_kernel hb hd e] with d hc
  by_cases he : (e,d) ∈ {p : Directions | ‖(p.1:Velocity)-(p.2:Velocity)‖ ≤ δ}
  · rw [window,indicator_of_mem he,← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ polarConstant (l/6) ν₀ * δ^2 * δ^ν₀)]
    exact le_mul_of_one_le_left' (by simpa using ENNReal.ofReal_le_ofReal (hc he))
  rw [window,indicator_of_notMem he]
  exact zero_le _

end Nested.Endpoint
end Fisher.LocalCap
end FengWangKac.Boltzmann
