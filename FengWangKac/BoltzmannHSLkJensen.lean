import FengWangKac.BoltzmannHSLkCurvature

/-! # Jensen inequalities for midpoint recoil and partial energy mixing -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Uniform
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ}


private theorem convex_shift (hs : 0 ≤ s) (hx : 0 < x) (n : ℕ)
    (hK : K = bound n * shape n s x / x ^ 2) :
    ConvexOn ℝ (Ioc 0 (2 * x)) (fun z => K / 2 * z ^ 2 - shape n s z) := by
  let g := fun z => K / 2 * z ^ 2 - shape n s z
  have h (z : ℝ) (hz : 0 < z) : HasDerivAt g
      (K * z - deriv (shape n s) z) z := by
    rw [(shape_has hs hz n).deriv]
    have hp : HasDerivAt (fun y : ℝ => K / 2 * y ^ 2) (K * z) z := by
      convert ((hasDerivAt_id' z).fun_pow 2).const_mul (K / 2) using 1
      norm_num
      ring
    exact hp.fun_sub (shape_has hs hz n)
  have h' (z : ℝ) (hz : 0 < z) : HasDerivAt (deriv g)
      (K - deriv (deriv (shape n s)) z) z := by
    have he : deriv g =ᶠ[𝓝 z] fun y => K * y - deriv (shape n s) y := by
      filter_upwards [isOpen_Ioi.eventually_mem hz] with t ht using (h t ht).deriv
    have hd : HasDerivAt (fun y => K * y) K z := by
      simpa using (hasDerivAt_id' z).const_mul K
    exact (hd.fun_sub (shape_second hs hz n).differentiableAt.hasDerivAt).congr_of_eventuallyEq he
  refine convexOn_of_deriv2_nonneg' (convex_Ioc _ _)
    (fun z hz => (h z hz.1).differentiableAt.differentiableWithinAt)
    (fun z hz => (h' z hz.1).differentiableAt.differentiableWithinAt) ?_
  intro z hz
  change 0 ≤ deriv (deriv g) z
  rw [(h' z hz.1).deriv]
  exact sub_nonneg.mpr ((shape_curvature hs hx hz n).trans_eq hK.symm)

theorem reflected_shape (hs : 0 ≤ s) (hx : 0 < x) (n : ℕ)
    (h₁ : z + d ∈ Ioc 0 (2 * x)) (h₂ : z - d ∈ Ioc 0 (2 * x)) :
    shape n s (z + d) + shape n s (z - d) - 2 * shape n s z ≤
      bound n * shape n s x / x ^ 2 * d ^ 2 := by
  have he := (convex_shift hs hx n rfl).2 h₁ h₂ (half_pos zero_lt_one).le
    (half_pos zero_lt_one).le (by norm_num)
  simp only [smul_eq_mul, show 1 / 2 * (z + d) + 1 / 2 * (z - d) = z by ring] at he
  linarith only [he]

theorem mixed_shape (hs : 0 ≤ s) (hx : 0 < x) (hy : 0 < y)
    (hc : |c| ≤ 1) (n : ℕ) :
    shape n s (average c x y) + shape n s (average c y x) ≤
      shape n s x + shape n s y := by
  have hp : 0 ≤ (1 + c) / 2 := by linarith only [(abs_le.mp hc).1]
  have hq : 0 ≤ (1 - c) / 2 := by linarith only [(abs_le.mp hc).2]
  have he : (1 + c) / 2 + (1 - c) / 2 = 1 := by ring
  have h₁ := (shape_convex hs n).2 (mem_Ioi.mpr hx) (mem_Ioi.mpr hy) hp hq he
  have h₂ := (shape_convex hs n).2 (mem_Ioi.mpr hy) (mem_Ioi.mpr hx) hp hq he
  simp only [smul_eq_mul] at h₁ h₂
  unfold average
  linarith only [h₁,h₂]

private theorem disparate_pos (hs : 0 ≤ s) (hx : 0 < x) (hy : 0 < y)
    (hle : 4 * y ≤ x) (hc : c ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    shape n s (average c x y) + shape n s (average c y x) ≤
      shape n s x + shape n s y - (1 - c ^ 2) / 8 * shape n s x := by
  have hm : 0 < (x + y) / 2 := by positivity
  have hh := (shape_convex hs n).2
  have h₁ := hh (mem_Ioi.mpr hx) (mem_Ioi.mpr hm) hc.1
    (sub_nonneg.mpr hc.2) (by ring)
  have h₂ := hh (mem_Ioi.mpr hy) (mem_Ioi.mpr hm) hc.1
    (sub_nonneg.mpr hc.2) (by ring)
  simp only [smul_eq_mul] at h₁ h₂
  rw [show c * x + (1 - c) * ((x + y) / 2) = average c x y by unfold average; ring] at h₁
  rw [show c * y + (1 - c) * ((x + y) / 2) = average c y x by unfold average; ring] at h₂
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left (shape_middle hs hx hy hle n)
    (sub_nonneg.mpr hc.2),mul_nonneg (sub_nonneg.mpr hc.2) (shape_pos hs hy n).le,
    mul_nonneg (sq_nonneg (1 - c)) (shape_pos hs hx n).le]

theorem disparate (hs : 0 ≤ s) (hx : 0 < x) (hy : 0 < y) (hle : 4 * y ≤ x)
    (hc : |c| ≤ 1) (n : ℕ) :
    shape n s (average c x y) + shape n s (average c y x) ≤
      shape n s x + shape n s y - (1 - c ^ 2) / 8 * shape n s x := by
  have h := disparate_pos hs hx hy hle (show |c| ∈ Icc (0 : ℝ) 1 from ⟨abs_nonneg _, hc⟩) n
  rw [sq_abs] at h
  rcases le_total 0 c with h₀ | h₀
  · rwa [abs_of_nonneg h₀] at h
  rwa [abs_of_nonpos h₀, show average (-c) x y = average c y x by unfold average; ring,
    show average (-c) y x = average c x y by unfold average; ring, add_comm] at h

end Continuation.Uniform
end FengWangKac.Boltzmann
