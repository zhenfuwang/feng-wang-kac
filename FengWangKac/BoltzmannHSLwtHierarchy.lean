import FengWangKac.BoltzmannHSLwtPrimitive

/-! # The viscosity tensor hierarchy and a pair uniqueness criterion for chaos -/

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

open Continuation Continuation.PairLimit Continuation.Viscosity
variable {u₁ : ℝ → Velocity → ℝ} {f₁ : Velocity → ℝ}
variable {P₁ : Scheme b γ f₀} {ρ : ℕ → ℕ}

open Partial.Smoothing

open Continuation.Fluctuation
variable {W₁ : Rate}

variable {U₁ : ∀ k, ℝ → Configuration k → ℝ}

theorem external_congr {F G : Configuration (k+1) → ℝ} (he : F =ᵐ[volume] G)
    (W : Rate) (P : Configuration k → ℝ) :
    external W F P = external W G P := by
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
  filter_upwards [he] with V hV
  rw [hV]

theorem expect_congr (he : F =ᵐ[volume] G) (P : Configuration n → ℝ) :
    expect F P = expect G P := by
  refine integral_congr_ae ?_
  filter_upwards [he] with V hV
  rw [hV]

theorem tensor_hierarchy (h : P₁.Limit ρ u₁) (hb : First b) :
    Hierarchy b γ f₀ (√(Fisher.information f₀)) (tensorPath u₁) := by
  have he (k : ℕ) (t : ℝ) (ht : 0 ≤ t) :
      tensorPath (version P₁ ρ) k t =ᵐ[volume] tensorPath u₁ k t :=
    tensor_ae (version_eq h ht) k
  refine ⟨fun k _ ht => tensor_law h ht k,fun k => ?_,?_,?_⟩
  · simp only [tensorPath,h.initial]
    exact EventuallyEq.rfl
  · intro k n ι t ht P hm hp
    have hc := tensor_consistent (version_density h ht) ι P hm hp
    exact (expect_congr (he n _ ht) (P ∘ select ι)).symm.trans
      (hc.trans (expect_congr (he k _ ht) P))
  intro k s t L M P hs ht _ hl hm
  obtain ⟨hi,hq⟩ := tensor_equation (version_limit h) (fun t ht => version_density h ht)
    hb hs ht hl hm
  have hr : (fun r => external (full b γ) (tensorPath (version P₁ ρ) (k+1) r) P) =ᵐ[
      volume.restrict (Ioc s t)] (fun r => external (full b γ) (tensorPath u₁ (k+1) r) P) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hR
    exact external_congr (he _ _ (hs.trans hR.1.le)) _ _
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht] at hi ⊢
  rw [intervalIntegral.integral_of_le ht] at hq ⊢
  rw [expect_congr (he _ _ (hs.trans ht)),expect_congr (he _ _ hs),
    integral_congr_ae hr] at hq
  exact ⟨hi.congr hr,hq⟩

/-- Uniqueness at level two in the class of consistent Fisher-controlled
hierarchies suffices. The initial data and the per-label bound are fixed. -/
def PairUnique (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (I : ℝ) :=
  ∀ U V, Hierarchy b γ f I U → Hierarchy b γ f I V →
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), U 2 t =ᵐ[volume] V 2 t

theorem chaos_of_unique (hP : P₁.Limit ρ u₁) (hf : Appendix.Datum f₀ C₀ a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hu : PairUnique b γ f₀ (√(Fisher.information f₀))) :
    UniformChaos (particles hf.slice hb.folded hγ) u₁ := by
  refine (iff_factorization hP hf hb hν hγ hg hd).mpr ?_
  intro φ U hl
  exact hu U (tensorPath u₁) (hl.hierarchy (chain hf.slice hb hν hγ hg hd))
    (tensor_hierarchy hP (first_of_power hb hν))

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
