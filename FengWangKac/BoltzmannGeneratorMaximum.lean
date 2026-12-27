import FengWangKac.BoltzmannLaplaceEvolution
import FengWangKac.BoltzmannGeneratorBound

/-! # A one-sided maximum estimate on each kinetic energy shell -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B : ℝ → ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p q : Pair} {σ τ : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}

def masterCap (n : ℕ) (L : ℝ) := ((n:ℝ)-1)⁻¹ * pairs (fun _ _ : Fin n => L)

theorem masterCap_nonneg (hn : 2 ≤ n) (hL : 0 ≤ L) : 0 ≤ masterCap n L := by
  refine mul_nonneg (partner_nonneg hn) ?_
  simpa [pairs] using pairs_mono (A := fun _ _ : Fin n => 0) (B := fun _ _ => L)
    (fun _ _ _ => hL)

theorem step_maximum (hw : W.pair.Bounded L) (i j : Fin n) (hV : F V ≤ M)
    (hc : ∀ σ, F (collide i j V σ) ≤ M) :
    step W i j F V ≤ L*(M-F V) := by
  have hm := sub_nonneg.mpr hV
  have hi : Integrable (fun σ => W (extract i j V,σ)) surface :=
    hw.integrable (extract i j V)
  unfold step
  by_cases hu : Integrable (fun σ => W (extract i j V,σ) *
      (F (collide i j V σ) - F V)) surface
  · refine (integral_mono hu (hi.mul_const (M-F V))
      (fun σ => mul_le_mul_of_nonneg_left (sub_le_sub (hc σ) le_rfl) (W.nonneg _))).trans ?_
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hw.bound (extract i j V)) hm
  rw [integral_undef hu]
  exact mul_nonneg hw.nonneg hm

theorem master_maximum (hw : W.pair.Bounded L) (hn : 2 ≤ n)
    (hV : totalKinetic V = K) (hc : ∀ U, totalKinetic U = K → F U ≤ M) :
    master W F V ≤ masterCap n L * (M-F V) := by
  rw [master,masterCap,mul_assoc,mul_comm (pairs _),pairs_mul _ (M-F V)]
  refine mul_le_mul_of_nonneg_left (pairs_mono (fun i j _ => ?_)) (partner_nonneg hn)
  rw [mul_comm]
  exact step_maximum hw i j (hc _ hV) (fun σ => hc _ ((totalKinetic_collide i j V σ).trans hV))

end FengWangKac.Boltzmann
