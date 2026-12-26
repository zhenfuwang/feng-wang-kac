import FengWangKac.SharpCommonKernel

/-! # Joint continuity of spatial derivatives of time-dependent tests -/

noncomputable section
open Real Set
open scoped ContDiff
namespace FengWangKac.Sharp.First
open Higher HigherBernstein Bernstein

structure Spatial (k : ℕ) (f : ℝ → Velocity → ℝ) : Prop where
  smooth : ∀ t, 0 ≤ t → ContDiff ℝ ∞ (f t)
  cont : ∀ I : Word, I.length ≤ k →
    ContinuousOn (fun z : ℝ × Velocity => partialD I (f z.1) z.2) (Ici 0 ×ˢ univ)

variable {k : ℕ} {f g : ℝ → Velocity → ℝ}

namespace Spatial

theorem constant (k : ℕ) {φ : Velocity → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    Spatial k (fun _ => φ) :=
  ⟨fun _ _ => hφ,fun I _ => ((HigherBernstein.smooth hφ I).continuous.comp
    continuous_snd).continuousOn⟩

theorem joint (h : Spatial k f) :
    ContinuousOn (fun z : ℝ × Velocity => f z.1 z.2) (Ici 0 ×ˢ univ) :=
  h.cont [] (Nat.zero_le _)

theorem diff (h : Spatial k f) (t : ℝ) (ht : 0 ≤ t) : Differentiable ℝ (f t) :=
  (h.smooth t ht).differentiable (by simp)

theorem lower (h : Spatial (k+1) f) : Spatial k f :=
  ⟨h.smooth,fun I hi => h.cont I (hi.trans (Nat.le_succ k))⟩

theorem step (h : Spatial (k+1) f) (i : Fin 3) :
    Spatial k (fun t => D (basis i) (f t)) := by
  refine ⟨fun t ht => smooth_D (h.smooth t ht) _,fun I hi => ?_⟩
  have hu := h.cont (I ++ [i]) (by simpa using hi)
  simp_rw [Ordered.derivative_append] at hu
  exact hu

theorem extend (h : Spatial k f)
    (hu : ∀ i, Spatial k (fun t => D (basis i) (f t))) : Spatial (k+1) f := by
  refine ⟨h.smooth,fun I hi => ?_⟩
  induction I using List.reverseRecOn with
  | nil => exact h.joint
  | append_singleton I i _ =>
    simp_rw [Ordered.derivative_append]
    exact (hu i).cont I (by simpa using hi)

theorem zero (hs : ∀ t, 0 ≤ t → ContDiff ℝ ∞ (f t))
    (hc : ContinuousOn (fun z : ℝ × Velocity => f z.1 z.2) (Ici 0 ×ˢ univ)) :
    Spatial 0 f := by
  refine ⟨hs,fun I hi => ?_⟩
  have hh : I = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hi)
  subst I
  exact hc

theorem congr (h : Spatial k f) (he : ∀ t, 0 ≤ t → ∀ v, f t v = g t v) : Spatial k g := by
  have hs (t) (ht : 0 ≤ t) := funext (he t ht)
  refine ⟨fun t ht => (hs t ht) ▸ h.smooth t ht,fun I hi => (h.cont I hi).congr ?_⟩
  intro z hz
  exact congrArg (fun q => partialD I q z.2) (hs z.1 hz.1).symm

theorem add (h : Spatial k f) (l : Spatial k g) : Spatial k (fun t v => f t v + g t v) := by
  induction k generalizing f g with
  | zero => exact zero (fun t ht => (h.smooth t ht).add (l.smooth t ht)) (h.joint.add l.joint)
  | succ k ih =>
    refine (ih h.lower l.lower).extend fun i => ?_
    exact (ih (h.step i) (l.step i)).congr fun t ht v =>
      (D_add (h.diff t ht) (l.diff t ht) _ _).symm

theorem mul (h : Spatial k f) (l : Spatial k g) : Spatial k (fun t v => f t v * g t v) := by
  induction k generalizing f g with
  | zero => exact zero (fun t ht => (h.smooth t ht).mul (l.smooth t ht)) (h.joint.mul l.joint)
  | succ k ih =>
    refine (ih h.lower l.lower).extend fun i => ?_
    exact ((ih (h.step i) l.lower).add (ih h.lower (l.step i))).congr fun t ht v =>
      (D_mul (h.diff t ht) (l.diff t ht) _ _).symm

end Spatial
end FengWangKac.Sharp.First
