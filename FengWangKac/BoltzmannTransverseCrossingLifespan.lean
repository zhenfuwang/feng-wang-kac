import FengWangKac.BoltzmannTransverseCrossingLocal
import FengWangKac.BoltzmannTransverseCrossingTune
import FengWangKac.BoltzmannMassCrossingContinuation
import FengWangKac.BoltzmannMassCrossingLocal

/-! # Uniform existence time without a uniform entropy, peak or Fisher bound -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}
namespace TransverseCrossing
open FarDecay
open LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}
open CapMass
variable {q₁ : ℝ → Velocity → ℝ} {U₁ ε₁ c₂ C₂ a₃ L₂ V₁ δ₃ : ℝ}
variable {d₄ d₅ h₄ h₅ χ₀ p₄ K₂ L₁ L₂' G₂ G₁ Q₁ Q₂ A₂ E₂ Z₂ s₁ υ : ℝ}
variable {Ω : Set Velocity} {M₃ c₃ G₃ l₃ A₃ : ℝ}
open SharpCooling Partial CriticalStability
variable {j₀ : ℕ} {k₀ : ℝ}
variable {κ₀ κ₁ κ₂ κ₃ γ₂ γ₃ U₃ N₄ d₆ M₂ J₂ η₁ : ℝ} {w₁ : Tuning κ₀ ν₀}
open Appendix.Regularized
variable {a₄ V₂ U₄ s₂ R₁ Y₃ N₅ κ₄ : ℝ} {n₆ n₇ : ℕ}
open MassCrossing

def Starts (b : Angular) (γ₀ ν₀ U J N M a ε₀ V T : ℝ) (n₁ : ℕ) : Prop :=
  ∀ ⦃γ κ Λ C a₁ L : ℝ⦄ ⦃f : Velocity → ℝ⦄, Datum f C a₁ L → VerySoft γ → γ₀ ≤ γ →
    κ = -(γ+ν₀) → 2 ≤ κ → Fisher.SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
    Data f U J a ε₀ (-(γ₀+ν₀)) n₁ → Relaxation.moment (2*(n₁+6)) f ≤ N →
    ∃ q c C' a' A' L', q 0 = f ∧ LogSolution b γ q T c C' a' A' L' ∧
      (∀ t ∈ Icc 0 T, CapMass.Growth (q t) 0 U (-(γ₀+ν₀)) ∧
        Relaxation.moment (2*(n₁+6)) (q t) ≤ M) ∧
      ∀ t ∈ Ioc 0 T, ∀ v, q t v ≤ SharpCooling.upper ν₀ (-(γ₀+ν₀)) V t

theorem lifespan (h₀ : VerySoft γ₀) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hκ₀ : 2 < -(γ₀+ν₀)) (hU : 2 ≤ U) (J : ℝ) :
    ∃ n₁ : ℕ, ∃ ε₀ > (0:ℝ), ∀ N : ℝ, ∃ M > (0:ℝ), ∀ ⦃a : ℝ⦄, a ∈ Ioc (0:ℝ) (1/5) →
      ∃ V ≥ (1:ℝ), ∃ T ∈ Ioc (0:ℝ) 1, Starts b γ₀ ν₀ U J N M a ε₀ V T n₁ := by
  let R := 2*(1+|J|)
  have hR : 1 ≤ R := by unfold R; linarith [abs_nonneg J]
  have hJ : 4*J ≤ R^2 := by unfold R; nlinarith [le_abs_self J,abs_nonneg J]
  obtain ⟨n,ε,hε,hh⟩ := tune h₀ hb hκ₀ hU hR
  refine ⟨n,ε,hε,fun N => ?_⟩
  obtain ⟨M,hM,hm⟩ := MassCrossing.moments hb.folded h₀ (by linarith : 1 ≤ U) n N
  refine ⟨M,hM,?_⟩
  intro a ha
  obtain ⟨V,hV,h⟩ := hh ha
  obtain ⟨T,hT,h'⟩ := h M
  refine ⟨V,hV,T,hT,?_⟩
  intro γ κ Λ C a' L f hf hγ hg he hk hg' hd hi hN
  obtain ⟨S⟩ := scheme_exists hf hb hγ hg' hd (by linarith only [he,hk])
  obtain ⟨φ,u,hl⟩ := S.limit_exists
  have hs := h' hγ hg
  have he' := hm hγ hg
  have hsol : Solvable b γ f T := by
    refine exists_path_at (V := V) (by linarith only [h₀.1,hb.exponent.1] : -(γ₀+ν₀) < 3) hl hb hf hg' hd he hk hT.1 ?_
    intro t c C a A L q ht hq hq₀
    exact (local_bounds hs hR hJ hl hq hq₀ hb hi ht.2 he' hN).2 t
      (right_mem_Ioc.mpr ht.1)
  obtain ⟨q,c,C',a'',A',L',hq₀,hq⟩ := hsol
  exact ⟨q,c,C',a'',A',L',hq₀,hq,local_bounds hs hR hJ hl hq hq₀ hb hi le_rfl he' hN⟩

end TransverseCrossing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
