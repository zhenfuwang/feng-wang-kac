import FengWangKac.SharpLowerWeakKernel

/-! # Admissibility of compact tests and measurability of the full weak kernel -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace FengWangKac.Sharp.Lower

variable {n k : ℕ} {F G X Y : Configuration n → ℝ} {a B C D M : ℝ}
open Rosenthal Ghost
variable {r : ℕ} {p l L : ℝ} {f : Velocity → ℝ}
open DualFlux
variable {A : Velocity →L[ℝ] Velocity}
variable {d c : ℝ} {P : ℝ → Configuration n → ℝ} {t T : ℝ} {u : ℝ → Velocity → ℝ}
variable {U H : ℝ}
variable {Y₂ Z₂ : Configuration 2 → ℝ} {K : Velocity × Velocity → ℝ}
  {i j : Fin n} {J : ℝ}
variable {b : InitialBounds} {σ : ℝ → Velocity → DiffusionFrame}
open First
variable {H₁ H₂ : Velocity × Velocity → ℝ}
variable {φ ψ : Velocity → ℝ}
variable {v w : Velocity}

theorem admissible_compact (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) : Admissible φ := by
  have hg := smooth_gradient hc
  have ht : HasCompactSupport (gradient φ) :=
    (hk.fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ Velocity).symm) (map_zero _)
  obtain ⟨C,hC⟩ := (ht.fderiv ℝ).exists_bound_of_continuous (hg.continuous_fderiv (by simp))
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuous hc.continuous
  have hb := (norm_nonneg _).trans (hB 0)
  refine ⟨hc,⟨C,(norm_nonneg _).trans (hC 0),fun x y => ?_⟩,B,hb,fun v => ?_⟩
  · exact (convex_univ (𝕜 := ℝ) (E := Velocity)).norm_image_sub_le_of_norm_fderiv_le
      (fun v _ => hg.differentiable (by simp) v) (fun v _ => hC v) (mem_univ y) (mem_univ x)
  rw [← Real.norm_eq_abs]
  exact (hB v).trans (le_mul_of_one_le_right hb (le_add_of_nonneg_right (sq_nonneg _)))

theorem weakKernel_symm (φ : Velocity → ℝ) (x y : Velocity) :
    weakKernel φ (x,y) = weakKernel φ (y,x) := by
  simp only [weakKernel,Prod.swap_prod_mk,eq_comm (a := x) (b := y),add_comm]

theorem weakKernel_cont (hc : ContDiff ℝ ∞ φ) (z : Velocity × Velocity) (hz : z.1 ≠ z.2) :
    ContinuousAt (weakKernel φ) z := by
  have h₁ := directed_continuous hc hz
  have h₂ : ContinuousAt (fun w => directed φ w.swap) z :=
    (directed_continuous hc hz.symm).comp (f := Prod.swap) continuous_swap.continuousAt
  refine ((h₁.add h₂).div_const 2).congr ?_
  filter_upwards [isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds hz] with w hw
  exact (if_neg (show w.1 ≠ w.2 from hw)).symm

theorem weakKernel_measurable (hc : ContDiff ℝ ∞ φ) : Measurable (weakKernel φ) := by
  let S := {z : Velocity × Velocity | z.1 = z.2}
  have hs : MeasurableSet S := (isClosed_eq continuous_fst continuous_snd).measurableSet
  have ht : ContinuousOn (weakKernel φ) Sᶜ :=
    fun z hz => (weakKernel_cont hc z hz).continuousWithinAt
  classical
  have he : S.piecewise (fun _ => (0:ℝ)) (weakKernel φ) = weakKernel φ := by
    ext z
    by_cases hz : z.1 = z.2 <;> simp [S,Set.piecewise,weakKernel,hz]
  exact he ▸ (continuous_const.continuousOn.measurable_piecewise ht hs :
    Measurable (S.piecewise (fun _ => (0:ℝ)) (weakKernel φ)))

theorem Admissible.kernel (h : Admissible φ) : ∃ C ≥ (0:ℝ), Kernel C (weakKernel φ) := by
  obtain ⟨C,hC,hl⟩ := h.lip
  refine ⟨21*C,by positivity,⟨weakKernel_measurable h.smooth,?_⟩,weakKernel_symm φ,
    weakKernel_cont h.smooth⟩
  intro x y
  by_cases hxy : x = y
  · simp [weakKernel,hxy,inverse]
  have h₁ := directed_bound h.smooth hC hl hxy
  have h₂ := directed_bound h.smooth hC hl (Ne.symm hxy)
  rw [show inverse y x = inverse x y by unfold inverse; rw [norm_sub_rev]] at h₂
  simp only [weakKernel,hxy,if_false,Prod.swap_prod_mk,abs_div,abs_of_pos (zero_lt_two : (0:ℝ) < 2)]
  exact (div_le_iff₀ zero_lt_two).mpr ((abs_add_le _ _).trans
    ((add_le_add h₁ h₂).trans_eq (by ring)))

end FengWangKac.Sharp.Lower
