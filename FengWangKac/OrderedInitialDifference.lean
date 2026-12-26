import FengWangKac.OrderedInitialNorm
import FengWangKac.InitialVectorDifferenceBasic

/-!
# Second differences of products of jets

The lower factors have quadratic second differences. For the highest
first derivatives of a component we leave room for the square root
of the coupled dissipation in the same product estimate.
-/

noncomputable section
open Real Metric Set
open scoped ContDiff InnerProductSpace

namespace FengWangKac.OrderedInitial
open Higher Bernstein HigherBernstein Ordered
open InitialDifference (diff)

variable {K R B H : ℝ} {x h : Velocity} {f g : Velocity → ℝ}

structure Increment (f : Velocity → ℝ) (x h : Velocity) (K : ℝ) : Prop where
  value : |f x| ≤ K
  plus : |f (x+h) - f x| ≤ 3*K*‖h‖
  minus : |f (x-h) - f x| ≤ 3*K*‖h‖

theorem increment (hx : ‖x‖ ≤ R) (hh : ‖h‖ ≤ 1) (hd : Differentiable ℝ f)
    (hf : |f x| ≤ K) (hb : ∀ i z, ‖z‖ ≤ R+1 → |D (basis i) f z| ≤ K) :
    Increment f x h K := by
  have hle (v : Velocity) (hv : ‖v‖ = ‖h‖) : |f (x+v)-f x| ≤ 3*K*‖h‖ := by
    obtain ⟨s,hs,he⟩ := InitialCoupling.mean hd x v
    have hz : ‖x + s • v‖ ≤ R+1 := by
      refine (norm_add_le _ _).trans (add_le_add hx ?_)
      rw [norm_smul,Real.norm_of_nonneg hs.1.le,hv]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2.le).trans hh
    rw [he,← hv]
    exact InitialCoupling.apply_le _ (fun i => hb i _ hz) _
  exact ⟨hf,hle h rfl,by simpa only [sub_eq_add_neg] using hle (-h) (norm_neg _)⟩

theorem difference (hx : ‖x‖ ≤ R) (hh : ‖h‖ ≤ 1) (hd : Differentiable ℝ f)
    (hg : ∀ i, Differentiable ℝ (D (basis i) f))
    (hb : ∀ i j z, ‖z‖ ≤ R+1 → |D (basis i) (D (basis j) f) z| ≤ K) :
    |diff f x h| ≤ 9*K*‖h‖^2 := by
  have hs := gradient_diff hg
  refine InitialSharp.second_difference_bound hd _ _ (fun z _ => hs z) ?_
  intro z hz
  rw [mem_closedBall,dist_eq_norm] at hz
  exact hessian_bound hs _ (fun i j => hb i j z (by linarith only [norm_sub_norm_le z x,hx,hz,hh]))

def productCost (K B : ℝ) := 2*K*B + 2*(3*K)^2

theorem product_bound (hK : 0 < K) (hH : ‖h‖^2 ≤ H)
    (hf : Increment f x h K) (hg : Increment g x h K)
    (hdf : |diff f x h| ≤ B*H) (hdg : |diff g x h| ≤ B*H) :
    |diff (fun y => f y * g y) x h| ≤ productCost K B * H := by
  have he : diff (fun y => f y * g y) x h =
      f x * diff g x h + g x * diff f x h +
      ((f (x+h)-f x)*(g (x+h)-g x)+(f (x-h)-f x)*(g (x-h)-g x)) := by
    unfold diff
    ring
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_)
  simp only [abs_mul]
  refine (add_le_add (add_le_add
    (mul_le_mul hf.value hdg (abs_nonneg _) hK.le)
    (mul_le_mul hg.value hdf (abs_nonneg _) hK.le))
    (add_le_add (mul_le_mul hf.plus hg.plus (abs_nonneg _) (by positivity))
      (mul_le_mul hf.minus hg.minus (abs_nonneg _) (by positivity)))).trans ?_
  unfold productCost
  linarith only [mul_le_mul_of_nonneg_left hH (sq_nonneg (3*K))]

end FengWangKac.OrderedInitial
