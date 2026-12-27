import FengWangKac.BoltzmannMaxwellPairDual

/-! # Maxwell duality for the particle generator -/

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

open Finset

def configDot (V Ξ : Configuration n) := ∑ k, ⟪V k,Ξ k⟫_ℝ
def restDot (i j : Fin n) (V Ξ : Configuration n) :=
  ∑ k ∈ (univ.erase i).erase j, ⟪V k,Ξ k⟫_ℝ
def laplaceTest (Ξ V : Configuration n) := exp (configDot V Ξ)

theorem configDot_comm (V Ξ : Configuration n) : configDot V Ξ = configDot Ξ V :=
  sum_congr rfl fun _ _ => real_inner_comm _ _

theorem restDot_comm (i j : Fin n) (V Ξ : Configuration n) :
    restDot i j V Ξ = restDot i j Ξ V :=
  sum_congr rfl fun _ _ => real_inner_comm _ _

theorem configDot_split (h : i ≠ j) (V Ξ : Configuration n) :
    configDot V Ξ = pairDot (extract i j V) (extract i j Ξ) + restDot i j V Ξ := by
  unfold configDot
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ _
    (show j ∈ univ.erase i from mem_erase.mpr ⟨h.symm,mem_univ _⟩),← add_assoc]
  rfl

theorem configDot_collide (h : i ≠ j) (V Ξ : Configuration n) (σ : Direction) :
    configDot (collide i j V σ) Ξ =
      pairDot (outgoing (extract i j V) σ) (extract i j Ξ) + restDot i j V Ξ := by
  rw [configDot_split h,extract_collide h]
  apply congrArg (fun z : ℝ => pairDot (outgoing (extract i j V) σ) (extract i j Ξ) + z)
  unfold restDot
  apply sum_congr rfl
  intro k hk
  rw [collide_unaffected V σ (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1]

theorem IsMaxwell.step_dual (hw : IsMaxwell W g) (i j : Fin n) (V Ξ : Configuration n)
    (φ : ℝ → ℝ) :
    step W i j (fun U => φ (configDot U Ξ)) V = step W i j (fun U => φ (configDot U V)) Ξ := by
  by_cases h : i = j
  · subst i; simp
  simp only [step,configDot_collide h,configDot_split h V Ξ,configDot_split h Ξ V,
    restDot_comm i j Ξ V]
  exact hw.pair_dual (extract i j V) (extract i j Ξ) (fun r => φ (r + restDot i j V Ξ))

theorem IsMaxwell.master_dual (hw : IsMaxwell W g) (V Ξ : Configuration n) (φ : ℝ → ℝ) :
    master W (fun U => φ (configDot U Ξ)) V = master W (fun U => φ (configDot U V)) Ξ := by
  simp only [master,hw.step_dual _ _ V Ξ]

theorem IsMaxwell.laplace_dual (hw : IsMaxwell W g) (V Ξ : Configuration n) :
    master W (laplaceTest Ξ) V = master W (laplaceTest V) Ξ :=
  hw.master_dual V Ξ exp

theorem continuous_laplaceTest (Ξ : Configuration n) : Continuous (laplaceTest Ξ) := by
  unfold laplaceTest configDot
  fun_prop

end FengWangKac.Boltzmann
