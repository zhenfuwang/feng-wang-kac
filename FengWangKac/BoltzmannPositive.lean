import FengWangKac.BoltzmannL2
import FengWangKac.BoltzmannInvariantFlow

/-! # Positivity of the implicit and continuous evolutions in real L² -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

open scoped ENNReal
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}


namespace Form

variable {A : Form (Space μ)} {x y : Space μ} {t h : ℝ}

theorem positive_step (ha : ∀ f, A.energy |f| ≤ A.energy f) (hh : 0 ≤ h)
    (hx : 0 ≤ x) : 0 ≤ A.resolvent hh x := by
  let z := A.resolvent hh x
  have hd := norm_abs_sub_abs z x
  rw [abs_of_nonneg hx,norm_sub_rev z] at hd
  have hm := A.minimizing hh x |z|
  change ‖|z| - z‖^2 + (‖x-z‖^2 + h * A.energy z) ≤ _ at hm
  have he : ‖|z| - z‖^2 ≤ 0 := by
    linarith only [hm,pow_le_pow_left₀ (norm_nonneg _) hd 2,
      mul_le_mul_of_nonneg_left (ha z) hh]
  have hz := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (he.antisymm (sq_nonneg _))))
  exact (abs_nonneg z).trans hz.le

theorem positive_flow (ha : ∀ f, A.energy |f| ≤ A.energy f)
    (ht : 0 ≤ t) (hx : 0 ≤ x) : 0 ≤ A.flow t x :=
  A.flow_closed (K := Ici 0) isClosed_Ici
    (fun _ hh _ hy => positive_step ha hh hy) ht hx

theorem monotone_flow (ha : ∀ f, A.energy |f| ≤ A.energy f)
    (ht : 0 ≤ t) (h : x ≤ y) : A.flow t x ≤ A.flow t y := by
  have hp := positive_flow ha ht (sub_nonneg.mpr h)
  rwa [map_sub,sub_nonneg] at hp

theorem barrier (ha : ∀ f, A.energy |f| ≤ A.energy f) (ht : 0 ≤ t)
    (hy : A.energy y = 0) (hx : x ≤ y) : A.flow t x ≤ y :=
  (monotone_flow ha ht hx).trans_eq (flow_fixed ht hy)

end Form
end FengWangKac.Boltzmann
