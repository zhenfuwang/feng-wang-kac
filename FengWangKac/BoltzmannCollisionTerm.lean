import FengWangKac.BoltzmannTrilinearDerivative
import FengWangKac.SharpCommonTaylor

/-! # Regularity of the differentiated collision terms up to order three -/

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

theorem smooth_of_directions (hf : Differentiable ℝ f)
    (hd : ∀ i, ContDiff ℝ n (D (basis i) f)) : ContDiff ℝ (n+1 : ℕ) f := by
  rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
  refine ⟨hf,by simp,?_⟩
  have he : fderiv ℝ f = fun v => ∑ i, D (basis i) f v • EuclideanSpace.proj (𝕜 := ℝ) i := by
    funext v
    ext w
    rw [Sharp.Common.expansion,ContinuousLinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [he]
  exact ContDiff.sum fun i _ => (hd i).smul contDiff_const

def collisionTerm (ρ : Measure ℝ) (γ a : ℝ) (h : Velocity → ℝ) (I J K : Word) :=
  trilinear ρ γ (partialD I (thermal a 0)) (partialD J h) (partialD K h)

def regularCollision (ρ : Measure ℝ) (γ a : ℝ) (h : Velocity → ℝ) :=
  collisionTerm ρ γ a h [] [] []

variable [IsFiniteMeasure ρ]

theorem collisionTerm_direction (hγ : VerySoft γ) (hM : MaxwellBounds a Λ)
    (hc : Cubic h m L) (hw : I.length + J.length + K.length < 3) (i : Fin 3) :
    D (basis i) (collisionTerm ρ γ a h I J K) = fun v =>
      collisionTerm ρ γ a h (i::I) J K v + collisionTerm ρ γ a h I (i::J) K v +
        collisionTerm ρ γ a h I J (i::K) v := by
  exact trilinear_direction (ρ := ρ) (i := i) hγ (hM I (by omega))
    (hc.first_bound (I := J) (by omega)) (hc.first_bound (I := K) (by omega))
    (hM (i::I) (by simp; omega))

theorem collisionTerm_regular (hγ : VerySoft γ) (hM : MaxwellBounds a Λ)
    (hc : Cubic h m L) (hw : I.length + J.length + K.length + n ≤ 3) :
    ContDiff ℝ n (collisionTerm ρ γ a h I J K) := by
  induction n generalizing I J K with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact trilinear_continuous hγ (hM I (by omega)) (hc.sup (I := J) (by omega))
      (hc.sup (I := K) (by omega))
  | succ n ih =>
    refine smooth_of_directions (fun v => ?_) (fun i => ?_)
    · exact (trilinear_derivative (ρ := ρ) hγ (hM I (by omega))
        (hc.first_bound (I := J) (by omega)) (hc.first_bound (I := K) (by omega)) v).2.differentiableAt
    rw [collisionTerm_direction hγ hM hc (by omega)]
    exact ((ih (I := i::I) (J := J) (K := K) (by simp; omega)).add
      (ih (I := I) (J := i::J) (K := K) (by simp; omega))).add
        (ih (I := I) (J := J) (K := i::K) (by simp; omega))

theorem regularCollision_smooth (hγ : VerySoft γ) (hM : MaxwellBounds a Λ)
    (hc : Cubic h m L) : ContDiff ℝ 3 (regularCollision ρ γ a h) := by
  simpa only [regularCollision,Nat.cast_ofNat] using
    collisionTerm_regular (ρ := ρ) (I := []) (J := []) (K := []) (n := 3) hγ hM hc (by simp)

theorem regularCollision_bound (hb : b.Folded) (hρ : ρ ≤ angleMeasure b) (hγ : VerySoft γ)
    (hM : MaxwellBounds a Λ) (hc : Cubic h m L) (v : Velocity) :
    |regularCollision ρ γ a h v| ≤ lowCost a γ Λ (9*L) * b.betaTwo :=
  trilinear_low hb hρ hγ hM.base (hc.test (I := []) (by simp))
    (hc.sup_nine (I := []) (by simp)) v

end FengWangKac.Boltzmann
