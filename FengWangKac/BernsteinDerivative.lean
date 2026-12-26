import FengWangKac.BernsteinMixed
import FengWangKac.BernsteinTime
import FengWangKac.BernsteinQuotient

/-!
# Time differentiation of the logarithmic gradient

The mixed derivative identity follows from symmetry of the second
Fréchet derivative on the open space-time domain. In the final identity
the direction is the score at a single point, held fixed.
-/

noncomputable section
open Real Set Filter InnerProductSpace
open scoped InnerProductSpace ContDiff Topology

namespace FengWangKac.Bernstein

variable {g : ℝ × Velocity → ℝ} {t : ℝ} {v : Velocity}

private theorem D_time (hd : DifferentiableAt ℝ g (t,v)) :
    deriv (fun s => g (s,v)) t = D ((1 : ℝ), (0 : Velocity)) g (t,v) :=
  (hd.hasFDerivAt.comp_hasDerivAt t (f := fun s => (s,v))
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t v))).deriv

private theorem D_space (hd : DifferentiableAt ℝ g (t,v)) (p : Velocity) :
    D p (fun x => g (t,x)) v = D ((0 : ℝ), p) g (t,v) :=
  DFunLike.congr_fun (hd.hasFDerivAt.comp v (f := fun x => (t,x))
    ((hasFDerivAt_const t v).prodMk (hasFDerivAt_id v))).fderiv p

theorem time_gradient_diff (hg : ContDiffOn ℝ ∞ g (Ioi 0 ×ˢ univ)) (ht : 0 < t)
    (v : Velocity) : DifferentiableAt ℝ (fun s => gradient (fun x => g (s,x)) v) t := by
  have hh : ContDiffOn ℝ ∞ (fun s => gradient (fun x => g (s,x)) v) (Ioi 0) :=
    (smooth_joint_gradient hg).comp (contDiff_prodMk_left v).contDiffOn
      fun _ h => ⟨h,mem_univ _⟩
  exact (hh.contDiffAt (Ioi_mem_nhds ht)).differentiableAt (by simp)

theorem time_space (hg : ContDiffOn ℝ ∞ g (Ioi 0 ×ˢ univ)) (ht : 0 < t)
    (v p : Velocity) :
    ⟪deriv (fun s => gradient (fun x => g (s,x)) v) t,p⟫_ℝ =
      D p (fun x => deriv (fun s => g (s,x)) t) v := by
  have h := smooth_at hg ht v
  have hd (r : ℝ × Velocity) : DifferentiableAt ℝ (D r g) (t,v) :=
    ((h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
  have ha : (fun x => deriv (fun s => g (s,x)) t) =
      fun x => D ((1 : ℝ), (0 : Velocity)) g (t,x) :=
    funext fun x => D_time ((smooth_at hg ht x).differentiableAt (by simp))
  have hb : (fun s => D ((0 : ℝ),p) g (s,v)) =ᶠ[𝓝 t]
      (fun s => ⟪gradient (fun x => g (s,x)) v,p⟫_ℝ) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    rw [gradient_inner, D_space ((smooth_at hg hs v).differentiableAt (by simp))]
  have hG := time_gradient_diff hg ht v
  rw [ha, D_space (hd _), D_comm h, ← D_time (hd _), hb.deriv_eq,
    (hG.hasDerivAt.inner ℝ (hasDerivAt_const t p)).deriv, inner_zero_right, zero_add]

theorem time_squared_gradient (hg : ContDiffOn ℝ ∞ g (Ioi 0 ×ˢ univ)) (ht : 0 < t)
    (v : Velocity) :
    deriv (fun s => ‖gradient (fun x => g (s,x)) v‖ ^ 2) t =
      2 * D (gradient (fun x => g (t,x)) v) (fun x => deriv (fun s => g (s,x)) t) v := by
  rw [(time_gradient_diff hg ht v).hasDerivAt.norm_sq.deriv, real_inner_comm, time_space hg ht]

end FengWangKac.Bernstein
