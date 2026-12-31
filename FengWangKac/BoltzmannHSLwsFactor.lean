import FengWangKac.BoltzmannHSLwsTrace

/-! # Entropic chaos is equivalent to pair factorization in every hierarchy cluster -/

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

/-- A separate exceptional set of times is allowed for each strong cluster point. -/
def PairFactorization (Z : ∀ n, ℝ → State n) (u : ℝ → Velocity → ℝ) : Prop :=
  ∀ φ U, Limit Z φ U → ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
    U 2 t =ᵐ[volume] tensorDensity (u t)

theorem Chain.factorized (hz : Chain b γ f₀ I Z) (h : Integrable (fun v => ‖v‖^2 * f₀ v))
    (hm : ∀ t, 0 ≤ t → (∫ v, u₁ t v) = 1) (hf : PairFactorization Z u₁) :
    PairLimitAE Z u₁ := by
  obtain ⟨φ,_,U,hu⟩ := hz.compact h (strictMono_id : StrictMono (id : ℕ → ℕ))
  filter_upwards [hf _ _ hu,ae_restrict_mem measurableSet_Ioi] with t htf ht
  have ht' := (mem_Ioi.mp ht).le
  refine hz.pair h ht' (hm t ht') ?_
  intro ψ U' hv
  have he : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), U' 2 r =ᵐ[volume] U 2 r := by
    filter_upwards [hf _ _ hv,hf _ _ hu] with r h₁ h₂
    exact h₁.trans h₂.symm
  exact ((hv.hierarchy hz).unique_trace (hu.hierarchy hz) hz.first hz.soft he ht').trans htf

theorem Limit.tensor (hu : Limit Z φ U) (hz : Chain b γ f₀ I Z)
    (hP : P₁.Limit ρ u₁) (hc : UniformChaos Z u₁) (k : ℕ) (ht : 0 ≤ t) :
    U k t =ᵐ[volume] tensorDensity (u₁ t) := by
  have hv := version_eq hP ht
  refine (hu.tensor_of_point hz ht (version_density hP ht)
    ((CompactChaos.point_ae hP ht).mp (CompactChaos.point hc ht)) ?_ k).trans (tensor_ae hv k)
  exact fun n hn => tensor_pair_congr (hc.finite n hn t ht) hv.symm

theorem iff_factorization (hP : P₁.Limit ρ u₁) (hf : Appendix.Datum f₀ C₀ a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) :
    UniformChaos (particles hf.slice hb.folded hγ) u₁ ↔
    PairFactorization (particles hf.slice hb.folded hγ) u₁ := by
  have hz := chain hf.slice hb hν hγ hg hd
  refine ⟨?_,fun hc => (iff_weak_pair hP hf hb hγ).mpr ?_⟩
  · intro hc φ U hu
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hu.tensor hz hP hc 2 (mem_Ioi.mp ht).le
  have hm (t) (ht : 0 ≤ t) : (∫ v, u₁ t v) = 1 :=
    (integral_congr_ae (version_eq hP ht)).symm.trans (version_density hP ht).mass
  exact (hz.factorized (LongTime.energy_int hf.slice.density hf.slice.bounds)
    hm hc).mono fun _ h => h.weak

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
