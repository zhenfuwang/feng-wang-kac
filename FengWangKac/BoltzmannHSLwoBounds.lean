import FengWangKac.BoltzmannHSLwoRates

/-! # Uniform bounds linear in the number of observed particles -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

open MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ} {i j : Fin n} {V W : Configuration n} {p : Pair} {σ e d : Direction}
variable {F G H : Configuration n → ℝ} {x y z : State n} {C : Set (State n)}
variable {b : Angular} {γ ε δ Λ c h s t a r M K L : ℝ}

variable {τ u ν₀ l D : ℝ} {β : ℝ → ℝ}
variable {f g q : C(Direction, ℝ)} {R : Orthogonal}

variable {P : ℝ → SphereOperator} {ξ η v w u₀ : Velocity}
variable {A : Velocity →L[ℝ] Velocity} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {α β₀ : ℝ} {π₀ : Equiv.Perm (Fin n)}

namespace Marginal
open LongTime KacFisherPropagation

variable {k : ℕ} {ι : Fin k ↪ Fin n} {i₀ j₀ : Fin k} {X₀ Y₀ : Configuration k}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : Configuration n → Velocity}
variable {C₀ A₀ I : ℝ} {f₀ : Velocity → ℝ}

variable {P₁ : Configuration (k+1) → ℝ}

theorem collision_bound (hf : FisherLaw F I) (hb : First b) (hγ : VerySoft γ)
    (ht : Lip G L) (hij : i ≠ j) : ‖collision (full b γ) F G i j‖ ≤ price b L I := by
  simpa only [collision,mul_comm (F _),Real.norm_eq_abs] using
    (hf.integrated_step hb hγ hij ht).2

theorem internal_bound (hf : FisherLaw P₀ I) (hb : First b) (hγ : VerySoft γ)
    (ht : Lip Q₀ L) :
    ‖internal (full b γ) P₀ Q₀‖ ≤ ((k:ℝ)-1)*k*(price b L I/2) := by
  refine (pairs_norm (P := collision (full b γ) P₀ Q₀) (Q := fun _ _ => price b L I)
    (fun i j hij => collision_bound hf hb hγ ht hij.ne)).trans_eq ?_
  have he := pair_projection (fun _ : Fin k => price b L I/2)
  simpa only [show price b L I/2 + price b L I/2 = price b L I by ring,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc] using he

theorem external_bound (hf : FisherLaw P₁ I) (hb : First b) (hγ : VerySoft γ)
    (ht : Lip Q₀ L) :
    ‖external (full b γ) P₁ Q₀‖ ≤ k * price b L I := by
  unfold external
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => price b L I)
    fun p _ => collision_bound hf hb hγ (ht.pull (observe k)) (Fin.succ_ne_zero p)).trans_eq ?_)
  simp

theorem drift_bound (h₀ : FisherLaw P₀ I) (h₁ : FisherLaw P₁ I) (hb : First b)
    (hγ : VerySoft γ) (ht : Lip Q₀ L) (hn : 2 ≤ n) (hk : k+1 ≤ n) :
    ‖drift (full b γ) n P₀ P₁ Q₀‖ ≤ k * price b L I := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hₐ : (0:ℝ) < n-1 := by linarith only [hn']
  rw [drift,norm_mul,Real.norm_of_nonneg (inv_pos.mpr hₐ).le,inv_mul_le_iff₀ hₐ]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Real.norm_of_nonneg (Nat.cast_nonneg _)]
  refine (add_le_add (internal_bound h₀ hb hγ ht)
    (mul_le_mul_of_nonneg_left (external_bound h₁ hb hγ ht) (Nat.cast_nonneg _))).trans ?_
  rw [Nat.cast_sub (Nat.le_of_succ_le hk)]
  have h := (norm_nonneg _).trans (internal_bound h₀ hb hγ ht)
  linarith only [h]

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
