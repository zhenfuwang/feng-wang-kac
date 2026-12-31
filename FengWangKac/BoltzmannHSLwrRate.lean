import FengWangKac.BoltzmannHSLwrCut

/-! # Dimension-independent estimate on the quartic master drift -/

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

variable {Z : ∀ n, ℝ → State n} {φ ψ : ℕ → ℕ}
variable {U : ∀ k, ℝ → Configuration k → ℝ}

theorem quartic_drift (hf : FisherLaw F I) (hb : First b) (hγ : VerySoft γ)
    (hδ : 0 < δ) (hn : 2 ≤ n) (m : ℕ) :
    ‖action b γ F (mask m * quartic)‖ ≤
      angularCost b * (2*δ*expect F (mask m * quartic) + n*(δ⁻¹*(1+I^2)/2)) := by
  have h : 1 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨_,hl⟩ := quartic_test n m
  let g := fun i => angularCost b * (2*δ*budget4 m F i + δ⁻¹*(1+I^2)/2)
  have hp (i j : Fin n) (hij : i < j) :
      ‖collision (full b γ) F (mask m * quartic) i j‖ ≤ g i + g j := by
    refine (quartic_pair_bound hf hb hγ hδ hij.ne m).trans_eq ?_
    unfold g
    ring
  rw [(hf.master hb hγ (lip_of_test hl)).2,norm_mul,
    Real.norm_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr h.le))]
  refine (mul_le_mul_of_nonneg_left (pairs_norm hp)
    (inv_nonneg.mpr (sub_nonneg.mpr h.le))).trans_eq ?_
  rw [pair_projection,inv_mul_cancel_left₀ (sub_ne_zero.mpr h.ne')]
  simp only [g,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,clipped_sum hf.integrable]

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
