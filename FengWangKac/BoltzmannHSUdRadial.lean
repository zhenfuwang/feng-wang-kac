import FengWangKac.BoltzmannHSUdEvent

/-! # Radial integration of the third-difference estimate -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade.Third
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
section
variable {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι} {F : ι → Velocity → ℝ}

theorem through_inc (h : Through π₀ F f) (x : Velocity) :
    Through π₀ (fun j => inc x (F j)) (inc x f) := by
  refine ⟨fun v => (h.int (v+x)).sub' (h.int v),fun v => ?_⟩
  simp only [inc]
  rw [integral_sub (h.int _) (h.int _),h.eq,h.eq]

theorem through_cube (h : Through π₀ F f) (x y z : Velocity) :
    Through π₀ (fun j => cube x y z (F j)) (cube x y z f) :=
  through_inc (through_inc (through_inc h z) y) x
end

theorem paired_integral (hf : Background f M) (hγ : VerySoft γ) (hs : FoldAngle s) :
    Through (spinLaw γ) (fun X => paired γ s X f) (fun v => Decay.angularDrift γ f v s) := by
  have he (X) : paired γ s X f = fun v => sample γ s X f v + sample γ (-s) X f v :=
    funext (paired_eq γ s X f)
  simp_rw [he]
  exact through_spin hf hγ hs

theorem loss_meas (hf : Continuous f) (x y z v : Velocity) (s : ℝ) :
    Measurable (loss x y z f v s) := by
  have hi := cube_cont hf x y z
  unfold loss
  exact (measurable_const.sub (hi.measurable.comp
    (measurable_const.add (continuous_recoil s).measurable))).mul
    (hf.measurable.comp (continuous_partner continuous_const continuous_id).measurable)

theorem loss_nonneg (hn : ∀ w, 0 ≤ f w)
    (hm : ∀ w, cube x y z f w ≤ cube x y z f v) (s : ℝ) (X : Spin) :
    0 ≤ loss x y z f v s X :=
  mul_nonneg (sub_nonneg.mpr (hm _)) (hn _)

theorem loss_int (hf : Data f M C a) (hγ : VerySoft γ) (m : Mesh x y z h)
    (v : Velocity) (s : ℝ) :
    Integrable (loss x y z f v s) (spinLaw γ) := by
  refine ((hf.background.partner_int hγ v).const_mul (4*M*h^2)).mono'
    (loss_meas hf.second.continuous _ _ _ _ _).aestronglyMeasurable ?_
  filter_upwards with X
  rw [Real.norm_eq_abs,loss,abs_mul,abs_of_pos (hf.density.pos _)]
  exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans
    ((add_le_add (cube_uniform hf.second m _) (cube_uniform hf.second m _)).trans_eq
      (by ring))) (hf.density.pos _).le

def price (γ : ℝ) := momentCost γ 1 polynomialMass

theorem price_nonneg (γ : ℝ) : 0 ≤ price γ :=
  momentCost_nonneg γ zero_le_one polynomialMass_nonneg

theorem radial_bound (hf : Data f M C a) (m : Mesh x y z h)
    (hm : ∀ w, cube x y z f w ≤ cube x y z f v)
    (hγ : VerySoft γ) (hs : FoldAngle s) :
    cube x y z (fun w => Decay.angularDrift γ f w s) v +
      (∫ X, loss x y z f v s X ∂spinLaw γ) ≤ error M h s * price γ := by
  have ht := through_cube (paired_integral hf.background hγ hs) x y z
  have hi : Expected volume (tail 8) polynomialMass := ⟨tail_int (by decide),le_rfl⟩
  have hh := (hγ.spin_moment v (tail_continuous 8).measurable
    (fun w => (tail_pos _ _).le) (tail_one 8) hi).scale (error_nonneg M s m.scale.1.le)
  have hl := loss_int hf hγ m v s
  rw [ht.eq v,← integral_add (ht.int v) hl]
  exact (integral_mono ((ht.int v).add hl) hh.integrable
    (paired_bound hf.second hf.background.nonneg m hm hγ hs)).trans hh.le

end Appendix.ClassicalUpgrade.Third
end FengWangKac.Boltzmann
