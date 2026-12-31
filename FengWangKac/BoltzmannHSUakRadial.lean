import FengWangKac.BoltzmannHSUakHardy

/-! # A two-scale radial majorant for the inverse-square potential -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace

namespace FengWangKac.Boltzmann.Continuation.Viscosity.FluxSpace
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {I α Q₀ q p x y z F G r₀ : ℝ}
variable {X : Spin}
variable {P : Spin × Velocity → ℝ}
open Fisher.Temporal.Dual

variable {Z Φ : ℝ → ℝ}

open Fisher.LocalCap

def cap (a r : ℝ) := min (a^4) ((|r|^4)⁻¹)

theorem cap_nn (a r : ℝ) : 0 ≤ cap a r := by unfold cap; positivity

theorem cap_meas : Measurable (fun x : ℝ × ℝ => cap x.1 x.2) := by
  unfold cap
  fun_prop

theorem cap_integral (ha : 0 ≤ a) :
    Expected (volume.restrict (Ioi (0:ℝ))) (cap a) (2*a^3) := by
  rcases ha.eq_or_lt with ha|ha
  · have h : cap 0 = (fun _ => 0) := by
      funext r
      unfold cap
      rw [zero_pow (by decide : (4:ℕ) ≠ 0),min_eq_left (by positivity)]
    rw [← ha,h]
    exact ⟨integrable_zero _ _ _,by simp⟩
  have hr := inv_pos.mpr ha
  have hm : Measurable (cap a) := cap_meas.comp (measurable_const.prodMk measurable_id)
  have h₁ : Expected (volume.restrict (Ioc (0:ℝ) a⁻¹)) (cap a) (a^3) := by
    have hu : Expected (volume.restrict (Ioc (0:ℝ) a⁻¹)) (fun _ => a^4) (a^3) := by
      refine ⟨integrable_const _,?_⟩
      rw [setIntegral_const,volume_real_Ioc_of_le hr.le,sub_zero,smul_eq_mul]
      field_simp
      exact le_rfl
    exact hu.mono hm (cap_nn a) fun _ => min_le_left _ _
  have h₂ : Expected (volume.restrict (Ioi a⁻¹)) (cap a) (a^3) := by
    have hu : Expected (volume.restrict (Ioi a⁻¹)) (fun r => r^(-4:ℝ)) (a^3) := by
      have h : (-4:ℝ) < -1 := by norm_num
      refine ⟨integrableOn_Ioi_rpow_of_lt h hr,?_⟩
      rw [integral_Ioi_rpow_of_lt h hr,show (-4:ℝ)+1= -(↑(3:ℕ):ℝ) by norm_num,
        Real.rpow_neg hr.le,Real.rpow_natCast,inv_pow,inv_inv]
      push_cast
      linarith [pow_pos ha 3]
    refine hu.mono_ae hm (ae_of_all _ (cap_nn _)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr'
    have hr₀ : 0 < r := hr.trans hr'
    rw [show (-4:ℝ) = -(↑(4:ℕ):ℝ) by norm_num,Real.rpow_neg hr₀.le,Real.rpow_natCast,cap,
      abs_of_pos hr₀]
    exact min_le_right _ _
  have he : Ioi (0:ℝ) = Ioc 0 a⁻¹ ∪ Ioi a⁻¹ := by
    ext r
    simp only [mem_Ioi,mem_union,mem_Ioc]
    constructor
    · intro h
      exact (le_or_gt r a⁻¹).imp (fun h' => ⟨h,h'⟩) id
    rintro (h|h)
    · exact h.1
    exact hr.trans h
  have hd : Disjoint (Ioc 0 a⁻¹) (Ioi a⁻¹) := disjoint_left.mpr fun r h h' => not_lt.mpr h.2 h'
  rw [he]
  refine ⟨IntegrableOn.union h₁.integrable h₂.integrable,?_⟩
  rw [setIntegral_union hd measurableSet_Ioi h₁.integrable h₂.integrable,two_mul]
  exact add_le_add h₁.le h₂.le

def surfaceCost := (surface univ).toReal * 2

theorem surfaceCost_nn : 0 ≤ surfaceCost := by unfold surfaceCost; positivity

theorem cap_spin (ha : 0 ≤ a) :
    Expected (spinLaw (-2)) (fun x => cap a x.1) (surfaceCost * a^3) := by
  have h := cap_integral ha
  have he : radialLaw (-2) = surface univ • volume.restrict (Ioi 0) := by
    simp [radialLaw]
  have hp : MeasurePreserving (fun x : Spin => x.1) (spinLaw (-2)) (radialLaw (-2)) :=
    measurePreserving_fst
  have hj : Integrable (cap a) (radialLaw (-2)) := by
    rw [he]
    exact h.integrable.smul_measure (measure_ne_top _ _)
  refine ⟨hp.integrable_comp_of_integrable hj,?_⟩
  rw [integral_preserving hp hj.aestronglyMeasurable,he,integral_smul_measure,smul_eq_mul,
    surfaceCost,mul_assoc]
  exact mul_le_mul_of_nonneg_left h.le ENNReal.toReal_nonneg

end FengWangKac.Boltzmann.Continuation.Viscosity.FluxSpace
