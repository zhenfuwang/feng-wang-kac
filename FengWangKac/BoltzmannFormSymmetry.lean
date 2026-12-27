import FengWangKac.BoltzmannInvariantFlow

/-! # Preservation of symmetries by uniqueness of the variational minimizer -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

namespace Form

variable {A B : Form E} {x y : E} {h s t : ℝ}


theorem step_symmetry (T : E →ₗᵢ[ℝ] E) (he : ∀ z, A.energy (T z) ≤ A.energy z)
    (hh : 0 ≤ h) (hx : T x = x) : T (A.resolvent hh x) = A.resolvent hh x := by
  let z := A.resolvent hh x
  have hd : ‖T z - x‖ = ‖x - z‖ := by
    have hd' := T.norm_map (z-x)
    rw [map_sub,hx,norm_sub_rev z] at hd'
    exact hd'
  have hm := A.minimizing hh x (T z)
  change ‖T z-z‖^2 + (‖x-z‖^2 + h * A.energy z) ≤ _ at hm
  rw [hd] at hm
  have hs : ‖T z-z‖^2 ≤ 0 := by
    linarith only [hm,mul_le_mul_of_nonneg_left (he z) hh]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (hs.antisymm (sq_nonneg _))))

theorem flow_symmetry (T : E →ₗᵢ[ℝ] E) (he : ∀ z, A.energy (T z) ≤ A.energy z)
    (ht : 0 ≤ t) (hx : T x = x) : T (A.flow t x) = A.flow t x :=
  A.flow_closed (K := {z | T z = z}) (isClosed_eq T.continuous continuous_id)
    (fun _ hh _ hz => step_symmetry T he hh hz) ht hx

end Form
end FengWangKac.Boltzmann
