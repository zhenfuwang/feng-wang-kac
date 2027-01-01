import FengWangKac.BoltzmannGradientChaosGap
import FengWangKac.BoltzmannStaticDeparture

/-! # Uniform particle entropy bounds in terms of the physical gradient -/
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

open Continuation.PairLimit Renewal.Sampling EntropySupport Late.Static

theorem elapsed (hl : S.Limit φ u) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hc : γ+ν₀ < -2) (m : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 1 ≤ R → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ s, 0 ≤ s → WeakPairConvergence (particles hf.slice hb.folded hγ) u s →
        ∀ t, s ≤ t → entropyAt (particles hf.slice hb.folded hγ) u n t ≤
          K * ((R^m)⁻¹ + R * response γ ν₀ u s t) + ε := by
  have hν : ν₀ < 1 := by linarith [hγ.1]
  obtain ⟨K,hK,h⟩ := envelope hl hf hb hν hγ hg hd m
  obtain ⟨P,hP,hp⟩ := gap hl hf hb hγ hg hd hc
  have hp' := zero_lt_one.trans_le hP
  refine ⟨K*P,by positivity,fun R hR ε hε => ?_⟩
  have hr := zero_lt_one.trans_le hR
  obtain ⟨T,_,hT⟩ := (Late.joint hl hf hb hγ hg hd hc.le).entropy ε hε
  filter_upwards [hT,h R hR T ε hε] with n hn he s hs hw t ht
  rcases le_total T t with h₁|h₁
  · have ha := (response_mem hl hb hc hs ht).1
    exact (hn t h₁).trans (le_add_of_nonneg_left (by positivity))
  obtain ⟨ρ₀,U,hu,A,hA⟩ := he
  refine (hA t ⟨hs.trans ht,h₁⟩).trans (add_le_add_right ?_ _)
  rw [mul_assoc K P,mul_add P,mul_left_comm P R]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (le_mul_of_one_le_left (by positivity) hP)
    (mul_le_mul_of_nonneg_left (hp ρ₀ U hu A s hs hw t ht) hr.le)) hK.le

theorem entropy (hl : S.Limit φ u) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hc : γ+ν₀ < -2) (hm : 0 < m) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ s, 0 ≤ s → WeakPairConvergence (particles hf.slice hb.folded hγ) u s →
        ∀ t, s ≤ t → entropyAt (particles hf.slice hb.folded hγ) u n t ≤
          K * (response γ ν₀ u s t)^(Late.Static.fraction m) + ε := by
  obtain ⟨K,hK,h⟩ := elapsed hl hf hb hγ hg hd hc m
  refine ⟨2*K,by positivity,fun ε hε => ?_⟩
  obtain ⟨A,hA⟩ := finitely_many hm hK (half_pos hε)
  have hz := A.eventually_all.mpr fun R _ => h R R.property _ (half_pos hε)
  filter_upwards [hz] with n hn s hs hw t ht
  obtain ⟨R,hR,hr⟩ := hA _ (response_mem hl hb hc hs ht)
  have he := hn R hR s hs hw t ht
  linarith only [he,hr]

end GradientChaos
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
