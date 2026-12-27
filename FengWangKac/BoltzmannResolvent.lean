import FengWangKac.BoltzmannForm

/-! # Variational bounds and comparison of resolvents for ordered forms -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

namespace Form

variable {A B : Form E} {x y : E} {h s t : ℝ}

def cost (A : Form E) (hh : 0 ≤ h) (x : E) :=
  ‖x - A.resolvent hh x‖^2 + h * A.energy (A.resolvent hh x)

theorem residual (A : Form E) (hh : 0 ≤ h) (x : E) :
    x - A.resolvent hh x = h • A.op (A.resolvent hh x) :=
  sub_eq_iff_eq_add'.mpr (A.step_eq hh x).symm

theorem minimizing (A : Form E) (hh : 0 ≤ h) (x y : E) :
    ‖y - A.resolvent hh x‖^2 + A.cost hh x ≤ ‖y-x‖^2 + h * A.energy y := by
  let z := A.resolvent hh x
  have he : ‖y-x‖^2 = ‖y-z‖^2 - 2 * (h * ⟪A.op z,y-z⟫_ℝ) + ‖x-z‖^2 := by
    rw [show y-x = (y-z) - (x-z) by abel,norm_sub_sq_real]
    congr 2
    rw [real_inner_comm,show x-z = h • A.op z from A.residual hh x,real_inner_smul_left]
  change ‖y-z‖^2 + (‖x-z‖^2 + h*A.energy z) ≤ _
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left (A.tangent z y) hh]

theorem cost_le (A : Form E) (hh : 0 ≤ h) (x : E) : A.cost hh x ≤ ‖x‖^2 := by
  have hh' := A.minimizing hh x 0
  have he : A.energy 0 = 0 := by simp [energy]
  rw [he,mul_zero,add_zero,zero_sub,norm_neg,zero_sub,norm_neg] at hh'
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans hh'

theorem cost_nonneg (A : Form E) (hh : 0 ≤ h) (x : E) : 0 ≤ A.cost hh x :=
  add_nonneg (sq_nonneg _) (mul_nonneg hh (A.nonneg _))

theorem residual_bound (A : Form E) (hh : 0 ≤ h) (x : E) :
    ‖x - A.resolvent hh x‖^2 ≤ h * A.energy x := by
  have hm := A.minimizing hh x x
  rw [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add] at hm
  exact (le_add_of_nonneg_right (A.cost_nonneg hh x)).trans hm

theorem smoothing (A : Form E) (hh : 0 ≤ h) (x : E) :
    h * A.energy (A.resolvent hh x) ≤ ‖x‖^2 :=
  (le_add_of_nonneg_left (sq_nonneg _)).trans (A.cost_le hh x)

theorem variation (A : Form E) (hh : 0 ≤ h) (x y : E) :
    ‖y - A.resolvent hh x‖^2 ≤
      ‖y-x‖^2 + h * (A.energy y - A.energy (A.resolvent hh x)) := by
  have hm := A.minimizing hh x y
  unfold cost at hm
  linarith only [hm,sq_nonneg ‖x - A.resolvent hh x‖]

theorem compare (hh : 0 ≤ h) (hab : ∀ y, A.energy y ≤ B.energy y) (x : E) :
    ‖B.resolvent hh x - A.resolvent hh x‖^2 ≤ B.cost hh x - A.cost hh x := by
  rw [le_sub_iff_add_le]
  exact (A.minimizing hh x (B.resolvent hh x)).trans
    (add_le_add (by rw [norm_sub_rev]) (mul_le_mul_of_nonneg_left (hab _) hh))

end Form
end FengWangKac.Boltzmann
