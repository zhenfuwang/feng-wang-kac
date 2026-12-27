import FengWangKac.SharpDualWeak
import FengWangKac.SharpDualDirection

/-! # Integrability and the weak equation for one regularized direction -/

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ContDiff
namespace FengWangKac.Sharp.DualFlux.Split

variable {N n m : ℕ} (e : Split N n m) {ε G H : ℝ} {f : Velocity → ℝ}
  {P : Configuration N → ℝ} {A : Configuration N → Configuration N}

private theorem integrable_clipped_inner {W X : Configuration N → Velocity} {C : ℝ}
    (hi : Integrable W) (hx : Continuous X) (h : ∀ V, ‖X V‖ ≤ C) :
    Integrable (fun V => ⟪W V,X V⟫_ℝ) := by
  have hm : Continuous (fun z : Velocity × Velocity => ⟪z.1,z.2⟫_ℝ) :=
    continuous_fst.inner continuous_snd
  have hs := hm.comp_aestronglyMeasurable
    (hi.aestronglyMeasurable.prodMk hx.aestronglyMeasurable)
  refine (hi.norm.mul_const C).mono' hs ?_
  filter_upwards with V
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (h V) (norm_nonneg _))

theorem direction_integrable (hε : 0 < ε) (h : FluxBounds f G H)
    (ha : HasWeakScore P A) (hi : Integrable P) (z : AffineMode) (j : Fin m) :
    Integrable (weakTest P A (direction e ε z j) (right e j)) ∧
    Integrable (fun V => ⟪V (right e j),direction e ε z j V⟫_ℝ * P V) := by
  let i := right e j
  let X := direction e ε z j
  have hx : ContDiff ℝ 1 X := direction_smooth e hε z j
  have hd : Integrable (fun V => particleDivergence X i V * P V) :=
    hi.bdd_mul (continuous_particleDivergence hx i).aestronglyMeasurable
      ⟨_,fun V => (Real.norm_eq_abs _).trans_le (direction_div_bound e hε h V z j)⟩
  have hr : Integrable (fun V => ⟪V i,X V⟫_ℝ * P V) := by
    have hc : Continuous (fun V : Configuration N => ⟪V i,X V⟫_ℝ) :=
      (continuous_apply i).inner hx.continuous
    refine hi.bdd_mul hc.aestronglyMeasurable ⟨ε⁻¹ * ‖z‖,fun V => ?_⟩
    exact (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right
      (norm_le_bracket _) (norm_nonneg _)).trans (direction_reg e hε V z j))
  have hX (V) : ‖X V‖ ≤ ε⁻¹ * ‖z‖ :=
    (le_mul_of_one_le_left (norm_nonneg _) (bracket_ge_one (V i))).trans (direction_reg e hε V z j)
  have hv : Integrable (fun V => ⟪P V • A V i,X V⟫_ℝ) :=
    integrable_clipped_inner (ha.integrable i) hx.continuous hX
  refine ⟨(hd.add'' hv).congr ?_,hr⟩
  filter_upwards with V
  rw [weakTest,add_mul,real_inner_smul_left,mul_comm (P V)]

theorem direction_zero (hε : 0 < ε) (h : FluxBounds f G H)
    (ha : HasWeakScore P A) (hi : Integrable P) (z : AffineMode) (j : Fin m)
    {a : Configuration n → ℝ} (hc : ContDiff ℝ ∞ a) (hk : HasCompactSupport a) :
    Integrable (fun V => a (passive e V) * weakTest P A (direction e ε z j) (right e j) V) ∧
    (∫ V, a (passive e V) * weakTest P A (direction e ε z j) (right e j) V) = 0 := by
  obtain ⟨ix,ir⟩ := direction_integrable e hε h ha hi z j
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hc.continuous
  have hv := ix.bdd_mul (hc.continuous.comp (passive_smooth e).continuous).aestronglyMeasurable
    ⟨C,fun _ => hC _⟩
  exact ⟨hv,weak_passive e ha hi j (direction_smooth e hε z j) ix ir a hv⟩

end FengWangKac.Sharp.DualFlux.Split
