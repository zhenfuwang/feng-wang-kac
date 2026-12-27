import FengWangKac.BoltzmannGridCompact

/-! # One subsequence on the entire time interval and velocity space -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Boltzmann

variable {b : Angular} {ε γ ν θ s t r c a L C T R m M : ℝ}
variable {σ τ ω e d : Direction} {v w y z : Velocity} {p : Pair}
variable {f g h : Velocity → ℝ} {β : ℝ → ℝ}

open Sums Higher HigherBernstein Bernstein
open scoped ContDiff

variable {P A B : Velocity → ℝ} {I J K : Word} {i j : Fin 3}
variable {n k : ℕ} {x : Spin} {L₀ K₀ Λ : ℝ}
variable {ρ : Measure ℝ} {δ : ℝ}

namespace LocalData

variable (D : LocalData b γ a f)

structure ApproxLimit where
  ε : ℕ → ℝ
  H : ℝ → Velocity → ℝ
  range : ∀ n, ε n ∈ Ioc (0:ℝ) 1
  zero : Tendsto ε atTop (𝓝 0)
  pointwise : ∀ t ∈ Icc 0 D.T, ∀ v,
    Tendsto (fun n => D.path (ε n) t v) atTop (𝓝 (H t v))

theorem limit_exists : Nonempty D.ApproxLimit := by
  letI : Nonempty (Icc 0 D.T) := ⟨⟨0,le_rfl,D.time_pos.le⟩⟩
  let e (n : ℕ) : ℝ := 1/(n+1:ℝ)
  have hε (n) : e n ∈ Ioc (0:ℝ) 1 :=
    ⟨by unfold e; positivity,one_div_le_one_div_of_le one_pos
      (le_add_of_nonneg_left (Nat.cast_nonneg n)) |>.trans_eq (by norm_num)⟩
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let u (n : ℕ) (x : (Icc 0 D.T) × Velocity) := D.path (e n) x.1 x.2
  have hd : Tendsto (fun n => e n * D.speedBound) atTop (𝓝 0) := by
    simpa only [zero_mul] using he.mul_const D.speedBound
  have hL : 0 < 9*D.L + D.speedBound := by linarith [D.one,D.speed_nonneg]
  have hu (n x) : |u n x| ≤ D.L := (D.path_cubic (hε n) x.1.property).bound [] (by simp) _
  have hm (n x y) : |u n x - u n y| ≤
      (9*D.L + D.speedBound)*dist x y + e n*D.speedBound := by
    unfold u
    rw [Prod.dist_eq,Subtype.dist_eq,Real.dist_eq,dist_eq_norm]
    refine (abs_sub_le _ (D.path (e n) x.1 y.2) _).trans ?_
    refine (add_le_add (D.path_spatial (hε n) x.1.property _ _)
      (D.path_temporal (hε n) y.2 y.1.property x.1.property)).trans ?_
    have ha := mul_le_mul_of_nonneg_left (le_max_right |x.1.val-y.1.val| ‖x.2-y.2‖)
      (show 0 ≤ 9*D.L by linarith [D.one])
    have hb := mul_le_mul_of_nonneg_right (le_max_left |x.1.val-y.1.val| ‖x.2-y.2‖)
      D.speed_nonneg
    linarith only [ha,hb]
  obtain ⟨φ,hφ,g,hg⟩ := approximate_compactness hd hL hu hm
  let H (t : ℝ) (v : Velocity) := if ht : t ∈ Icc 0 D.T then g (⟨t,ht⟩,v) else f v
  refine ⟨⟨e ∘ φ,H,fun n => hε _,he.comp hφ.tendsto_atTop,?_⟩⟩
  intro t ht v
  simpa only [H,dif_pos ht,u,Function.comp_apply] using hg (⟨t,ht⟩,v)

namespace ApproxLimit

variable {D : LocalData b γ a f} (U : D.ApproxLimit)

theorem lower (ht : t ∈ Icc 0 D.T) (v : Velocity) : D.m ≤ U.H t v :=
  ge_of_tendsto (U.pointwise t ht v) (Eventually.of_forall fun n =>
    (D.path_cubic (U.range n) ht).lower v)

@[simp] theorem initial : U.H 0 = f := by
  funext v
  exact tendsto_nhds_unique (U.pointwise 0 ⟨le_rfl,D.time_pos.le⟩ v)
    (by simp)

end ApproxLimit

end LocalData

end FengWangKac.Boltzmann
