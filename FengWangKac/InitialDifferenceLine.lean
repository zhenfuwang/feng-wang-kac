import FengWangKac.InitialBarrier
import FengWangKac.BernsteinMixed

/-!
# Second differences along coupled lines

At a maximum the base point travels along a diffusion column and
the increment travels along its first variation. All derivatives in
this file are ordinary derivatives of functions on the real line.
-/

noncomputable section
open Real Filter Finset
open scoped InnerProductSpace ContDiff Topology

namespace FengWangKac.InitialDifference

def diff (f : Velocity → ℝ) (x h : Velocity) := f (x+h) + f (x-h) - 2 * f x

def penalty (A B : ℝ) (y x h : Velocity) :=
  ‖h‖^2 * (A + B * (‖x-y‖^2 + ‖h‖^2))

theorem second_mul {u z : ℝ → ℝ}
    (hu : ContDiff ℝ (1 + 1) u) (hz : ContDiff ℝ (1 + 1) z) :
    deriv (deriv (fun s => u s * z s)) 0 =
      u 0 * deriv (deriv z) 0 + z 0 * deriv (deriv u) 0 + 2 * (deriv u 0 * deriv z 0) := by
  have du := hu.differentiable (by simp)
  have dz := hz.differentiable (by simp)
  have du' := hu.deriv'.differentiable le_rfl 0
  have dz' := hz.deriv'.differentiable le_rfl 0
  have he : deriv (fun s => u s * z s) = deriv u * z + u * deriv z :=
    funext fun s => deriv_fun_mul (du s) (dz s)
  rw [he, deriv_add (du'.mul (dz 0)) ((du 0).mul dz'),
    deriv_mul du' (dz 0), deriv_mul (du 0) dz']
  ring

theorem second_nonpos_at_max {g : ℝ → ℝ}
    (hg : Differentiable ℝ g) (hg' : DifferentiableAt ℝ (deriv g) 0)
    (hm : IsLocalMax g 0) : deriv (deriv g) 0 ≤ 0 := by
  by_contra! hpos
  have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp hg'.hasDerivAt).2
  obtain ⟨d, hd, hd'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hs (Ioi_mem_nhds hpos))
  have hn : ∀ᶠ y in 𝓝[>] (0:ℝ), g y ≤ g 0 := mem_nhdsWithin_of_mem_nhds hm
  obtain ⟨b, hb, hb'⟩ := ((show ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < y from self_mem_nhdsWithin).and
    (hn.and (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)))).exists
  obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope g (show 0 < b from hb)
    hg.continuous.continuousOn hg.differentiableOn
  have h : 0 < slope (deriv g) 0 c := hd' ⟨hc.1,hc.2.trans hb'.2⟩
  rw [slope_def_field, hm.deriv_eq_zero, sub_zero, sub_zero] at h
  have hc' : 0 < deriv g c := by
    by_contra! hn
    exact not_le.mpr h (div_nonpos_of_nonpos_of_nonneg hn hc.1.le)
  exact (not_le.mpr hc') (he.trans_le (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hb'.1) (sub_nonneg.mpr (le_of_lt hb))))

variable {f g : ℝ → ℝ}

theorem second_add (hf : ContDiff ℝ (1+1) f) (hg : ContDiff ℝ (1+1) g) :
    deriv (deriv (fun r => f r + g r)) 0 = deriv (deriv f) 0 + deriv (deriv g) 0 := by
  have he : deriv (fun r => f r + g r) = deriv f + deriv g :=
    funext fun r => deriv_add (hf.differentiable (by simp) r) (hg.differentiable (by simp) r)
  rw [he,deriv_add (hf.deriv'.differentiable le_rfl 0) (hg.deriv'.differentiable le_rfl 0)]

theorem second_sub (hf : ContDiff ℝ (1+1) f) (hg : ContDiff ℝ (1+1) g) :
    deriv (deriv (fun r => f r - g r)) 0 = deriv (deriv f) 0 - deriv (deriv g) 0 := by
  have he : deriv (fun r => f r - g r) = deriv f - deriv g :=
    funext fun r => deriv_sub (hf.differentiable (by simp) r) (hg.differentiable (by simp) r)
  rw [he,deriv_sub (hf.deriv'.differentiable le_rfl 0) (hg.deriv'.differentiable le_rfl 0)]

theorem second_const_mul (_hf : ContDiff ℝ (1+1) f) (a : ℝ) :
    deriv (deriv (fun r => a * f r)) 0 = a * deriv (deriv f) 0 := by
  simp

theorem diff_line {u : Velocity → ℝ} (hu : ContDiff ℝ (1+1) u)
    (x h p q : Velocity) :
    ContDiff ℝ (1+1) (fun r : ℝ => diff u (x+r • p) (h+r • q)) ∧
    deriv (deriv (fun r : ℝ => diff u (x+r • p) (h+r • q))) 0 =
      directionalSecond u (x+h) (p+q) + directionalSecond u (x-h) (p-q) -
      2 * directionalSecond u x p := by
  have hc (v w : Velocity) : ContDiff ℝ (1+1) (fun r : ℝ => u (v+r • w)) :=
    hu.comp (by fun_prop : ContDiff ℝ (1+1) (fun r : ℝ => v+r • w))
  have h₁ := hc (x+h) (p+q)
  have h₂ := hc (x-h) (p-q)
  have h₃ := (contDiff_const (c := (2:ℝ))).mul (hc x p)
  simp only [diff,show ∀ r : ℝ, x+r • p+(h+r • q) = (x+h)+r • (p+q) from
    fun r => by rw [smul_add]; abel,
    show ∀ r : ℝ, x+r • p-(h+r • q) = (x-h)+r • (p-q) from
    fun r => by rw [smul_sub]; abel]
  refine ⟨(h₁.add h₂).sub h₃,?_⟩
  rw [second_sub (h₁.add h₂) h₃,second_add h₁ h₂,second_const_mul (hc x p)]
  rfl

end FengWangKac.InitialDifference
