import FengWangKac.BoltzmannHSEvFrame

/-! # Joint continuity on compact strips with varying differences -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
open Fisher.LocalCap

open Appendix.Regularized Decay
variable {c₀ A₀ Λ : ℝ}
open Viscosity Appendix.ClassicalUpgrade
open Appendix.ClassicalUpgrade.HigherOrder
namespace Smoothing

variable {ν₁ μ α₀ Λ₀ W H : ℝ} {β₁ : ℝ → ℝ}
variable {ξ ξ' y₀ y₁ y₂ : Velocity} {J : Spin}
open Appendix.ClassicalUpgrade.HigherOrder.Spacetime
variable {xs ys zs : List Velocity} {i j' n' : ℕ}
variable {g₁ g₂ : Velocity → ℝ} {i' k₀ k₁ n₀ n₁ : ℕ}
variable {k₂ k₃ : ℕ}
variable {I : Set ℝ} {t t₀ : ℝ} {u' : ℝ → Velocity → ℝ}
section
variable {Y : Type*} [TopologicalSpace Y] {D₀ : Set Y}
variable {s₀ : Y → ℝ} {w₀ : Y → Velocity} {e : Y → Fin n → Velocity}

theorem joint_dirs (hu : Stable I u) (hs : ContinuousOn s₀ D₀) (ht : MapsTo s₀ D₀ I)
    (hw : ContinuousOn w₀ D₀) (hc : ContinuousOn e D₀)
    (he : ∀ y ∈ D₀, ∀ i, ‖e y i‖ ≤ 1) :
    ContinuousOn (fun y => directions (List.ofFn (e y)) (u (s₀ y)) (w₀ y)) D₀ := by
  induction n generalizing u with
  | zero =>
    simp only [List.ofFn_zero,directions]
    exact (joint_zero hu).comp (hs.prodMk hw) (fun y hy => ⟨ht hy,mem_univ _⟩)
  | succ n ih =>
    let F := fun (y : Y) (i : Fin n) => e y i.succ
    have hc' : ContinuousOn F D₀ := continuousOn_pi.mpr fun i => continuousOn_pi.mp hc i.succ
    have he' (y) (hy : y ∈ D₀) (i : Fin n) : ‖F y i‖ ≤ 1 := he y hy _
    have h₁ (i : Fin 3) : ContinuousOn
        (fun y => directions (List.ofFn (F y)) (along (axis i) (u (s₀ y))) (w₀ y)) D₀ :=
      ih (hu.spatial (axis_one i)) hc' he'
    have h₂ (i : Fin 3) : ContinuousOn (fun y => e y 0 i) D₀ :=
      (EuclideanSpace.proj i : Velocity →L[ℝ] ℝ).continuous.comp_continuousOn
        (continuousOn_pi.mp hc 0)
    refine ((((h₂ 0).mul (h₁ 0)).add ((h₂ 1).mul (h₁ 1))).add
      ((h₂ 2).mul (h₁ 2))).congr (fun y hy => ?_)
    rw [List.ofFn_succ]
    exact dirs_expand (fast_of_uniform hu.estimates (ht hy)) (unit_list (he' y hy)) _ _
end

abbrev Test (n : ℕ) := ℝ × Velocity × ℝ × Velocity × (Fin n → Velocity)

def box (n : ℕ) (a T R r : ℝ) : Set (Test n) :=
  Icc a T ×ˢ closedBall 0 R ×ˢ Icc r 1 ×ˢ closedBall 0 1 ×ˢ closedBall 0 1

theorem box_compact (n : ℕ) (a T R r : ℝ) : IsCompact (box n a T R r) :=
  isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_Icc.prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))))

def score (u : ℝ → Velocity → ℝ) (a d : ℝ) (xs : List Velocity)
    (t : ℝ) (v : Velocity) (h : ℝ) (ξ : Velocity) :=
  (t-a)^(d⁻¹)*inc ξ (directions xs (u t)) v / h^(1-d)

def value (u : ℝ → Velocity → ℝ) (a d : ℝ) (p : Test n) :=
  score u a d (List.ofFn p.2.2.2.2) p.1 p.2.1 p.2.2.1 (p.2.2.1 • p.2.2.2.1)

theorem norm_each {F : Fin n → Velocity} (hf : F ∈ closedBall 0 1) :
    ∀ i, ‖F i‖ ≤ 1 := by
  rw [mem_closedBall,dist_zero_right] at hf
  exact fun i => (norm_le_pi_norm _ _).trans hf

theorem joint (hu : Stable (Icc a T) u) (hd : Margin d) (hr : 0 < r) (R : ℝ) (n : ℕ) :
    ContinuousOn (value (n := n) u a d) (box n a T R r) := by
  let E := box n a T R r
  have hw : Continuous (fun p : Test n => p.2.1 + p.2.2.1 • p.2.2.2.1) := by fun_prop
  have hs : ContinuousOn (fun p : Test n => p.1) E := continuousOn_fst
  have ht : MapsTo (fun p : Test n => p.1) E (Icc a T) := fun _ hp => hp.1
  have he : Continuous (fun p : Test n => p.2.2.2.2) := by fun_prop
  have hi (p) (hp : p ∈ E) := norm_each hp.2.2.2.2
  have h₁ := joint_dirs hu hs ht hw.continuousOn he.continuousOn hi
  have h₂ := joint_dirs hu hs ht (continuous_snd.fst.continuousOn) he.continuousOn hi
  have h₃ : ContinuousOn (fun p : Test n => (p.1-a)^d⁻¹) E :=
    (hs.sub continuousOn_const).rpow_const (fun _ _ => Or.inr (inv_pos.mpr hd.pos).le)
  have h₄ : ContinuousOn (fun p : Test n => p.2.2.1^(1-d)) E :=
    (continuous_snd.snd.fst.continuousOn).rpow_const (fun _ _ => Or.inr hd.holder.1.le)
  exact (h₃.mul (h₁.sub h₂)).div h₄ (fun p hp =>
    (Real.rpow_pos_of_pos (hr.trans_le hp.2.2.1.1) _).ne')


end Smoothing

end FengWangKac.Boltzmann.Continuation.Partial
