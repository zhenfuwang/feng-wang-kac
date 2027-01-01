import FengWangKac.BoltzmannSharpTransferCompact
import FengWangKac.BoltzmannLargeTimeResult

/-! # A half-line bound uniform in all times of weak pair convergence -/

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
namespace SharpTransfer
variable {D₂ P₂ r₂' r₃' X₀ γ₀ α₀ A₂ Y₀ D₃ : ℝ}

theorem particles_global (hl : S.Limit φ u) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hc : γ+ν₀ ≤ -2) (hn : growth b γ f ≤ (n:ℝ)/2)
    (hk : 0 < k) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ s, 0 ≤ s → WeakPairConvergence (particles hf.slice hb.folded hγ) u s →
      ∀ t, s ≤ t → marginalDistance (particles hf.slice hb.folded hγ) u k N t <
        k * price b f n * (t-s)^(2/(-2-γ)) + ε := by
  have hp := price_nn hl n
  have ha : 0 < -2-γ := by linarith [hb.exponent.1]
  have hν : ν₀ < 1 := by linarith [hγ.1]
  have ht := (Late.joint hl hf hb hγ hg hd hc).marginal k hk
  obtain ⟨T,_,hT⟩ := ht (ε/2) (half_pos hε)
  filter_upwards [eventually_ge_atTop k,hT,particles_compact hl hf hb hν hγ hg hd
    ha (by ring) hn k T hε] with N hN ht' hd' s hs hw t hst
  rcases le_total T t with ht₁|ht₁
  · have hr := sub_nonneg.mpr hst
    exact ((ht' t ht₁).trans_lt (half_lt_self hε)).trans_le
      (le_add_of_nonneg_left (by positivity))
  have he := hd' s hs hw t ⟨hst,ht₁⟩
  simpa only [marginalDistance,block,dif_pos hN,Marginal.variation] using he

/-- The constant is independent of k, the tolerance, and both times. The
particle threshold may depend on k and on the tolerance. -/
theorem uniform_departure (hl : S.Limit φ u) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hc : γ+ν₀ ≤ -2) :
    ∃ K : ℝ, 0 < K ∧ ∀ k : ℕ, 0 < k → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N in atTop, ∀ s, 0 ≤ s → WeakPairConvergence (particles hf.slice hb.folded hγ) u s →
        ∀ t, s ≤ t → marginalDistance (particles hf.slice hb.folded hγ) u k N t <
          k * K * (t-s)^(2/(-2-γ)) + ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2*growth b γ f)
  have hp := price_nn hl n
  refine ⟨price b f n+1,by positivity,fun k hk ε hε => ?_⟩
  filter_upwards [particles_global hl hf hb hγ hg hd hc (n := n) (by linarith) hk hε]
    with N hN s hs hw t ht
  refine (hN s hs hw t ht).trans_le ?_
  have hr := sub_nonneg.mpr ht
  gcongr
  exact le_add_of_nonneg_right zero_le_one

end SharpTransfer
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
