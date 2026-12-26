import FengWangKac.KacFisherPropagationPairStep

/-!
# Preservation of pointwise bounds on each energy shell

Every radial function of total energy restricts to a radial function
of the relative velocity. In particular an implicit pair step preserves
both sides of any prescribed energy-dependent bounds wherever they
hold on a full shell.
-/

noncomputable section
open Finset Real
open scoped ContDiff InnerProductSpace

namespace FengWangKac.KacFisherPropagation
open Rotation

variable {N : ℕ} {i j : Fin N} {s h : ℝ} {F G : Configuration N → ℝ}

theorem twice_relative (i j : Fin N) (V : Configuration N) :
    V i - V j = (2:ℝ) • relative i j V := by
  rw [relative_eq,smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

theorem replacePair_energy (hij : i ≠ j) (V : Configuration N) (r : Velocity) :
    energy (replacePair i j V r) = energy V - 2 * ‖relative i j V‖^2 + 2 * ‖r‖^2 := by
  let S := (univ.erase i).erase j
  have he (W : Configuration N) :
      energy W = N + ((∑ k ∈ S, ‖W k‖^2) + ‖W j‖^2 + ‖W i‖^2) := by
    rw [energy_eq,← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ _
      (mem_erase.mpr ⟨hij.symm,mem_univ j⟩)]
  have hr : (∑ k ∈ S, ‖replacePair i j V r k‖^2) = ∑ k ∈ S, ‖V k‖^2 := by
    refine sum_congr rfl fun k hk => ?_
    rw [replacePair_other (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1]
  let z := r - relative i j V
  have hm : ⟪V i,z⟫_ℝ - ⟪V j,z⟫_ℝ = 2 * ⟪relative i j V,z⟫_ℝ := by
    rw [← inner_sub_left,twice_relative i j,real_inner_smul_left]
  have hn := norm_add_sq_real (relative i j V) z
  rw [show relative i j V + z = r from add_sub_cancel _ _] at hn
  rw [he,hr,he V,replacePair_left hij,replacePair_right hij,norm_add_sq_real,norm_sub_sq_real]
  unfold z at *
  linarith only [hm,hn]

theorem slice_compact (hij : i ≠ j) (hk : HasCompactSupport F) (V : Configuration N) :
    HasCompactSupport (slice i j F V) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (hk.isCompact.image (relative i j).continuous)
  intro r hr
  exact ⟨replacePair i j V r,subset_tsupport F hr,relative_replacePair hij V r⟩

theorem slice_energy_weight {ψ : ℝ → ℝ} (hij : i ≠ j) (hs : ContDiff ℝ ∞ ψ)
    (hk : HasCompactSupport ψ) (hp : ∀ y, 0 ≤ y → 0 ≤ ψ y) (V : Configuration N) :
    Weight (slice i j (ψ ∘ energy) V) := by
  refine ⟨slice_regular (hs.comp contDiff_energy) _ _ _,slice_compact hij
    (hasCompactSupport_comp_energy hk) _,fun r => hp _ ((Nat.cast_nonneg N).trans
      (energy_ge_count _)),?_,?_⟩
  · intro r
    simp only [slice,Function.comp_apply,replacePair_energy hij,norm_neg]
  · intro k r
    let a := energy V - 2 * ‖relative i j V‖^2
    let q := fun t : ℝ => ψ (a + 2 * t)
    have he : slice i j (ψ ∘ energy) V = q ∘ Solid.rad :=
      funext fun x => congrArg ψ (replacePair_energy hij V x)
    have hd : Differentiable ℝ q :=
      (hs.differentiable (by simp)).comp ((differentiable_id.const_mul 2).const_add a)
    have hx := (hd (Solid.rad r)).hasFDerivAt.comp r
      (Solid.rad_smooth.differentiable (by simp) r).hasFDerivAt
    rw [he,X,hx.fderiv,ContinuousLinearMap.comp_apply,
      show fderiv ℝ Solid.rad r (rot k r) = 0 from Solid.X_rad k r,map_zero]

theorem PairStep.shell_bounds (hij : i ≠ j) (hs : 0 < s) (hh : 0 ≤ h)
    (hg : ContDiff ℝ ∞ G) (hstep : PairStep i j s h F G) (V : Configuration N)
    {a b : ℝ} (hb : ∀ W, energy W = energy V → a ≤ F W ∧ F W ≤ b) :
    a ≤ G V ∧ G V ≤ b := by
  let r := relative i j V
  have hm (z) (hz : ‖z‖ = ‖r‖) : a ≤ slice i j F V z ∧ slice i j F V z ≤ b := by
    refine hb _ ?_
    rw [replacePair_energy hij,hz]
    unfold r
    ring
  have hd := slice_regular hg i j V
  have hh' : 0 ≤ h / 2 := by positivity
  obtain ⟨z,hz,hlo⟩ := resolvent_lower hs hh' hd r
  obtain ⟨w,hw,hup⟩ := resolvent_upper hs hh' hd r
  rw [hstep V] at hlo hup
  have he : slice i j G V r = G V := congrArg G (replacePair_self _ _ _)
  exact ⟨(hm z hz).1.trans (hlo.trans_eq he),he.symm.trans_le (hup.trans (hm w hw).2)⟩

end FengWangKac.KacFisherPropagation
