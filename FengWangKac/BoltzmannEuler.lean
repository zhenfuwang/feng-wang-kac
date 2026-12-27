import FengWangKac.BoltzmannFlow
import FengWangKac.BoltzmannStepLimit

/-!
# Implicit Euler error by telescoping the two energy inequalities

One inequality uses the continuous solution against the next discrete
value. The other uses that implicit step against the previous continuous
value. The energies of the discrete states cancel.
-/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

namespace Form

variable {A B : Form E} {x y : E} {h s t : ℝ}

theorem flow_variation (A : Form E) (hst : s ≤ t) (x y : E) :
    ‖A.flow t x - y‖^2 - ‖A.flow s x - y‖^2 ≤
      (A.energy y - A.energy (A.flow t x)) * (t-s) := by
  let f (r : ℝ) := ‖A.flow r x - y‖^2
  have hd (r : ℝ) : HasDerivAt f
      (2 * ⟪A.flow r x - y,-A.op (A.flow r x)⟫_ℝ) r :=
    ((A.derivative x r).sub_const y).norm_sq
  have hf : Differentiable ℝ f := fun r => (hd r).differentiableAt
  refine (convex_Iic t).image_sub_le_mul_sub_of_deriv_le hf.continuous.continuousOn
    hf.differentiableOn ?_ s hst t (mem_Iic.mpr le_rfl) hst
  intro r hr
  have hrt : r ≤ t := mem_Iic.mp (interior_subset hr)
  rw [(hd r).deriv,inner_neg_right,real_inner_comm,← inner_neg_right,neg_sub]
  exact (A.tangent _ _).trans (sub_le_sub_left (A.energy_decay x hrt) _)

theorem flow_smoothing (A : Form E) (ht : 0 ≤ t) (x : E) :
    t * A.energy (A.flow t x) ≤ ‖x‖^2 := by
  have he := A.flow_variation ht x 0
  have hz : A.energy 0 = 0 := by simp [energy]
  simp only [flow_zero,sub_zero,hz,zero_sub] at he
  linarith only [he,sq_nonneg ‖A.flow t x‖]

theorem euler_step (A : Form E) (hh : 0 ≤ h) (s : ℝ) (x y : E) :
    ‖A.flow (s+h) x - A.resolvent hh y‖^2 ≤ ‖A.flow s x - y‖^2 +
      h * (A.energy (A.flow s x) - A.energy (A.flow (s+h) x)) := by
  have hv := A.flow_variation (show s ≤ s+h from le_add_of_nonneg_right hh) x (A.resolvent hh y)
  linarith only [hv,A.variation hh y (A.flow s x)]

theorem euler_telescoping (A : Form E) (hh : 0 ≤ h) (k : ℕ) (x : E) :
    ‖A.flow (k*h) x - A.steps hh k x‖^2 ≤
      h * (A.energy x - A.energy (A.flow (k*h) x)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul,steps_succ]
    exact (A.euler_step hh (k*h) x (A.steps hh k x)).trans (by linarith only [ih])

theorem euler (A : Form E) (hh : 0 ≤ h) (k : ℕ) (x : E) :
    ‖A.flow (k*h) x - A.steps hh k x‖^2 ≤ h * A.energy x :=
  (A.euler_telescoping hh k x).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ (A.nonneg _)) hh)

end Form
end FengWangKac.Boltzmann
