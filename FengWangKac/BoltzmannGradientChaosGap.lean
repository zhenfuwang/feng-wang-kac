import FengWangKac.BoltzmannGradientChaosStability
import FengWangKac.BoltzmannStaticAge

/-! # Joint optimization of the elapsed-time and physical-gradient estimates -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}
variable {J : ℝ} {W' : Rate} {E : Event → ℝ}

open ParticleFI ParticleFI.Marginal KacFisherPropagation
variable {seq : ℕ → Velocity → ℝ} {ρ₀ : ℝ}
variable {U₀ : ∀ k, ℝ → Configuration k → ℝ} {r₁ : ℕ → ℝ}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : ∀ k, Configuration k → ℝ}
variable {F₁ : ℕ → Configuration k → ℝ} {i j₁ : Fin k}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Λ₀ : DeFinetti Y I} {σ : Direction}
variable {P₁ : Configuration (k+1) → ℝ} {i₁ : Fin (k+1)} {V : Configuration k}

variable {Φ₁ Φ₂ Q Z₁ : ℝ → ℝ} {p₀ : Polynomial ℝ}
variable {A₀ : Mixture b γ f I U₀}
variable {τ₀ a₀ a₁ q₀ q₁ r₂ r₃ : ℝ}
variable {a₀' a₁' q₀' q₁' : Velocity → ℝ} {V₁ : ℝ → Velocity → ℝ}
variable {χ : ℝ → ℝ → ℝ}
variable {A₁ : Velocity → ℝ}

open Fluctuation

variable {K₀ K₁ L₁ B₁ E₁ : ℝ}
variable {D₀ : Parameters γ κ n} {D₁ : ℕ → Parameters γ κ n}
variable {B₂ E₂ : ℝ → ℝ} {X₁ : ℕ → ℝ → ℝ}
open Continuation.PairLimit
namespace GradientChaos
variable {G₀ : Velocity → Velocity} {P₃ Q₃ Y₀ A₃ α₃ σ₀ : ℝ}
open Sharp.Sobolev
open TopologicalSpace

open Continuation.PairLimit Renewal.Sampling EntropySupport

def response (γ ν₀ : ℝ) (u : ℝ → Velocity → ℝ) (s t : ℝ) :=
  min (Late.Static.age γ s t) (departure γ ν₀ u s t)

theorem response_mem (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hs : 0 ≤ s) (ht : s ≤ t) :
    response γ ν₀ u s t ∈ Icc (0:ℝ) 1 :=
  ⟨le_min (Late.Static.age_mem γ ht).1 (nonneg hl hb (by linarith [S.soft.1]) hs ht),
    (min_le_left ..).trans (Late.Static.age_mem γ ht).2⟩

theorem gap (hl : S.Limit φ u) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hc : γ+ν₀ < -2) :
    ∃ P : ℝ, 1 ≤ P ∧ ∀ ρ₀ U, Marginal.Limit (particles hf.slice hb.folded hγ) ρ₀ U →
      ∀ A : Mixture b γ f (√(Fisher.information f)) U, ∀ s, 0 ≤ s →
      WeakPairConvergence (particles hf.slice hb.folded hγ) u s → ∀ t, s ≤ t →
        mixtureGap A u t ≤ P * response γ ν₀ u s t := by
  have hν : ν₀ < 1 := by linarith [hγ.1]
  obtain ⟨K,hK,h⟩ := Late.Static.departure hl hf hb hγ hg hd hc.le
  obtain ⟨n,hn⟩ := exists_nat_gt (2*factor b)
  let B := 2^n * (SharpTransfer.error b f*2^(γ+4)) * (1+(√(Fisher.information f))^2)
  let P := max K B
  have hp : 1 ≤ P := hK.trans (le_max_left ..)
  have hp' := zero_le_one.trans hp
  refine ⟨P,hp,fun ρ₀ U hu A s hs hw t ht => ?_⟩
  rw [response,mul_min_of_nonneg _ _ hp']
  refine le_min ((h ρ₀ U hu A s hs hw t ht).trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) (Late.Static.age_mem γ ht).1)) ?_
  have h₀ := mixture_zero hl (first_of_power hb hν) hs A
    (weak_factors hl hf hb hν hγ hg hd hs hw ρ₀ U hu)
  have hd' := nonneg hl hb hν hs ht
  rcases ht.eq_or_lt with rfl|hx
  · rw [h₀]
    exact mul_nonneg hp' hd'
  have hh := stability hl hb hc (n := n) (by linarith) A hs hx
  rw [h₀,zero_add] at hh
  refine hh.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right K B) hd'))
  unfold B
  exact le_of_eq (by ring)

end GradientChaos
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
