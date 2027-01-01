import FengWangKac.BoltzmannGradientChaosGap

/-! # Uniform marginal bounds in terms of the physical gradient -/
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

theorem marginals (hl : S.Limit φ u) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hc : γ+ν₀ < -2) :
    ∃ K : ℝ, 0 < K ∧ ∀ k : ℕ, 0 < k → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N in atTop, ∀ s, 0 ≤ s → WeakPairConvergence (particles hf.slice hb.folded hγ) u s →
        ∀ t, s ≤ t → marginalDistance (particles hf.slice hb.folded hγ) u k N t <
          k * K * response γ ν₀ u s t + ε := by
  obtain ⟨K,hK,h⟩ := gap hl hf hb hγ hg hd hc
  have hp := zero_lt_one.trans_le hK
  refine ⟨2*K,by positivity,fun k hk ε hε => ?_⟩
  have hν : ν₀ < 1 := by linarith [hγ.1]
  have hz := chain hf.slice hb hν hγ hg hd
  obtain ⟨T,_,hT⟩ := (Late.joint hl hf hb hγ hg hd hc.le).marginal k hk (ε/2) (half_pos hε)
  have hh : ∀ᶠ N in atTop, ∀ s, 0 ≤ s → WeakPairConvergence (particles hf.slice hb.folded hγ) u s →
      ∀ t ∈ Icc s T, Marginal.variation
        (block (particles hf.slice hb.folded hγ) k N t) (tensorDensity (u t)) <
          k * (2*K) * response γ ν₀ u s t + ε := by
    refine SharpTransfer.compact_bound hz (datum_energy hf) hl.density ?_ T hε
    intro ψ U hu s hs hw t ht
    obtain ⟨B⟩ := build_mixture (hu.hierarchy hz) (first_of_power hb hν)
      S.soft S.base (fun _ ha => ha.deFinetti)
    have he := h ψ U hu B s hs hw t ht
    have ht' := hs.trans ht
    have hi := SharpTransfer.mixture_distance (B.mix t) (hl.density _ ht') k
    simp only [max_eq_right ht'] at hi
    calc
      _ = ∫ V : Configuration k, |tensorDensity (u t) V - U k t V| :=
        integral_congr_ae (ae_of_all _ fun _ => abs_sub_comm _ _)
      _ ≤ 2*k*mixtureGap B u t := hi
      _ ≤ _ := (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 2*k)).trans_eq (by ring)
  filter_upwards [eventually_ge_atTop k,hT,hh] with N hN ht' hd' s hs hw t hst
  rcases le_total T t with ht₁|ht₁
  · have hr := (response_mem hl hb hc hs hst).1
    exact ((ht' t ht₁).trans_lt (half_lt_self hε)).trans_le
      (le_add_of_nonneg_left (by positivity))
  have he := hd' s hs hw t ⟨hst,ht₁⟩
  simpa only [marginalDistance,block,dif_pos hN,Marginal.variation] using he

end GradientChaos
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
