import FengWangKac.BoltzmannCollisionTerm

/-! # Distributing ordered derivatives among the three factors -/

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

theorem word_add (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) (hi : I.length ≤ n) :
    partialD I (fun v => f v + g v) = fun v => partialD I f v + partialD I g v := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    simp only [List.length_cons] at hi
    rw [HigherBernstein.cons,ih (by omega),HigherBernstein.cons,HigherBernstein.cons]
    exact funext (D_add (word_differentiable hf (by omega))
      (word_differentiable hg (by omega)) _)

theorem word_scale (hf : ContDiff ℝ n f) (hi : I.length ≤ n) (c : ℝ) :
    partialD I (fun v => c * f v) = fun v => c * partialD I f v := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    simp only [List.length_cons] at hi
    rw [HigherBernstein.cons,ih (by omega),HigherBernstein.cons]
    funext v
    rw [D,fderiv_const_mul (word_differentiable (I := I) hf (by omega) v),
      ContinuousLinearMap.smul_apply,smul_eq_mul]
    rfl

variable [IsFiniteMeasure ρ] {W : Word}

theorem collisionTerm_rule (hγ : VerySoft γ) (hM : MaxwellBounds a Λ) (hc : Cubic h m L)
    (hw : I.length + J.length + K.length + W.length < 3) (i : Fin 3) (v : Velocity) :
    partialD (W++[i]) (collisionTerm ρ γ a h I J K) v =
      partialD W (collisionTerm ρ γ a h (i::I) J K) v +
      partialD W (collisionTerm ρ γ a h I (i::J) K) v +
      partialD W (collisionTerm ρ γ a h I J (i::K)) v := by
  have hd (U V R : Word) (hu : U.length + V.length + R.length + W.length ≤ 3) :=
    collisionTerm_regular (ρ := ρ) (I := U) (J := V) (K := R) (n := W.length) hγ hM hc hu
  have h₁ := hd (i::I) J K (by simp; omega)
  have h₂ := hd I (i::J) K (by simp; omega)
  have h₃ := hd I J (i::K) (by simp; omega)
  rw [Ordered.derivative_append,HigherBernstein.cons,HigherBernstein.nil,
    collisionTerm_direction hγ hM hc (by omega),
    word_add (I := W) (f := fun v => collisionTerm ρ γ a h (i::I) J K v +
      collisionTerm ρ γ a h I (i::J) K v) (h₁.add h₂) h₃ le_rfl,
    word_add h₁ h₂ le_rfl]

theorem collisionTerm_estimate (hγ : VerySoft γ) (hM : MaxwellBounds a Λ) (hc : Cubic h m L)
    (hw : I.length + J.length + K.length + W.length ≤ 3) (v : Velocity)
    (R : Word → Word → Word → ℝ)
    (hr : ∀ i I J K, R (i::I) J K = 0)
    (hr' : ∀ i I J K, R I J (i::K) = 0)
    (hb : ∀ I J K : Word, I.length + J.length + K.length ≤ 3 →
      |collisionTerm ρ γ a h I J K v - R I J K| ≤ C) :
    |partialD W (collisionTerm ρ γ a h I J K) v - R I (W++J) K| ≤ 3^W.length * C := by
  induction W using List.reverseRecOn generalizing I J K with
  | nil => simpa using hb I J K (by simpa using hw)
  | append_singleton W i ih =>
    simp only [List.length_append,List.length_singleton] at hw
    have hp := ih (I := i::I) (J := J) (K := K) (by simp; omega)
    have ha := ih (I := I) (J := i::J) (K := K) (by simp; omega)
    have hq := ih (I := I) (J := J) (K := i::K) (by simp; omega)
    rw [hr,sub_zero] at hp
    rw [hr',sub_zero] at hq
    rw [collisionTerm_rule hγ hM hc (by omega),List.append_assoc,List.singleton_append,
      List.length_append,List.length_singleton,pow_succ]
    have hx := abs_le.mp hp
    have hy := abs_le.mp ha
    have hz := abs_le.mp hq
    exact abs_le.mpr ⟨by linarith only [hx.1,hy.1,hz.1],by linarith only [hx.2,hy.2,hz.2]⟩

end FengWangKac.Boltzmann
