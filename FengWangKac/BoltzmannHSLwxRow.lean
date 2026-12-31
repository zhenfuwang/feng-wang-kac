import FengWangKac.BoltzmannHSLwxNormalize

/-! # The conditional law given finitely many labels -/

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

open Continuation.Viscosity Sums

variable {A₁ : ∀ k, Configuration k → ℝ}

variable {f₁ g₁ j₁ d₁ : Velocity → ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {R₁ : Ω → Velocity → ℝ} {S₁ : ℕ → Ω → Velocity → ℝ}
variable {J₁ : Ω → ℝ} {J₂ : ℕ → Ω → ℝ}

variable {F₁ G₁ : Configuration (k+1) → ℝ}

variable {B₁ : Configuration k → Velocity → ℝ}
variable {T₁ : Configuration k × Velocity → ℝ}

theorem FisherLaw.represents (hf : FisherLaw F I) :
    ∃ G, Measurable G ∧ (∀ V, 0 ≤ G V) ∧ G =ᵐ[volume] F ∧ FisherLaw G I := by
  let h := hf.integrable.aemeasurable
  let G V := max 0 (h.mk F V)
  have he : F =ᵐ[volume] G := by
    filter_upwards [h.ae_eq_mk,hf.nonneg] with V hv hp
    simp only [G,← hv,max_eq_right hp]
  have hn V : 0 ≤ G V := le_max_left _ _
  exact ⟨G,measurable_const.max h.measurable_mk,hn,he.symm,
    ⟨hf.integrable.congr he,ae_of_all _ hn,(integral_congr_ae he.symm).trans hf.mass,
      hf.level,fisher_congr he hf.fisher⟩⟩

theorem row_test (hi : Integrable F₁) (he : F₁ =ᵐ[volume] G₁)
    (hm : Measurable T₁) (hb : ∀ p, ‖T₁ p‖ ≤ M) :
    (∫ W, ∫ v, T₁ (W,v) * row F₁ W v) =
      ∫ V, T₁ (select (observe k) V,V 0) * G₁ V := by
  let H := fun p : Configuration k × Velocity => T₁ p * row F₁ p.1 p.2
  have hh : Integrable H (volume.prod volume) :=
    (row_int hi).bdd_mul hm.aestronglyMeasurable ⟨_,hb⟩
  refine (integral_prod H hh).symm.trans ?_
  let L := fun V : Configuration (k+1) => T₁ (select (observe k) V,V 0)
  refine Eq.trans ?_ ((separateFirst_preserving k).integral_comp'
    (fun V => L V * F₁ V) |>.trans (expect_congr he (P := L)))
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  change T₁ (p.1,p.2) * F₁ (insertVelocity 0 p.2 p.1) =
    T₁ (select (observe k) (insertVelocity 0 p.2 p.1),
      insertVelocity 0 p.2 p.1 0) * F₁ (insertVelocity 0 p.2 p.1)
  rw [observe_insert,insertVelocity_same]

theorem row_marginal (hi : Integrable F₁) (he : F₁ =ᵐ[volume] A₁ (k+1))
    (hu : Consistent A₁ I) : rowMass (row F₁) =ᵐ[volume] A₁ k := by
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (row_int hi).integral_prod_left
    (hu.law k).integrable fun s hs _ => ?_
  let J := s.indicator (fun _ => (1:ℝ))
  have hm : Measurable J := measurable_const.indicator hs
  have hb (W : Configuration k) : ‖J W‖ ≤ 1 := by
    simp only [J,Set.indicator]; split <;> simp
  have hh := (row_test hi he (hm.comp measurable_fst) (fun p => hb p.1)).trans
    (hu.consistent (observe k) J hm hb)
  have hh' (B : Configuration k → ℝ) :
      (∫ W, J W * B W) = ∫ W in s, B W := by
    rw [← integral_indicator hs]
    exact integral_congr_ae (ae_of_all _ fun W => by
      simp only [J,Set.indicator]; split <;> simp)
  simp only [Function.comp_apply,integral_const_mul] at hh
  exact (hh' (rowMass (row F₁))).symm.trans (hh.trans (hh' (A₁ k)))

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
