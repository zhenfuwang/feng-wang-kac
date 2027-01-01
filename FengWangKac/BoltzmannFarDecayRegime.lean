import FengWangKac.BoltzmannFarDecaySmooth
import FengWangKac.BoltzmannFarDecayStarting

/-! # Critical thresholds independent of peak height and inverse moments -/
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
namespace FarDecay
open LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}
open CapMass
variable {q₁ : ℝ → Velocity → ℝ} {U₁ ε₁ c₂ C₂ a₃ L₂ V₁ δ₃ : ℝ}
variable {d₄ d₅ h₄ h₅ χ₀ p₄ K₂ L₁ L₂' G₂ G₁ Q₁ Q₂ A₂ E₂ Z₂ s₁ υ : ℝ}
variable {w₀ : Tuning κ ν₀}
open SharpCooling Partial CriticalStability
variable {j₀ : ℕ} {k₀ : ℝ}

def MomentControl (b : Angular) (γ U N M : ℝ) (n : ℕ) : Prop :=
  ∀ ⦃T c C a A L : ℝ⦄ ⦃q : ℝ → Velocity → ℝ⦄, LogSolution b γ q T c C a A L →
    moment (2*(n+6)) (q 0) ≤ N → ∀ t ∈ Icc 0 T,
    (∀ r ∈ Ioo 0 t, CapMass.Growth (q r) 0 U 2) → moment (2*(n+6)) (q t) < M

structure Regime (b : Angular) (γ ν₀ κ U c₀ N M R a ε₀ V : ℝ) (n₁ n₂ : ℕ) : Prop where
  base : 1 ≤ U
  margin : N < M
  floor : 0 < c₀
  size : a ∈ Ioc (0:ℝ) (1/5)
  available : a ≤ R
  high : 1 ≤ V
  order : 0 < n₂
  moment : MomentControl b γ U N M n₂
  mechanism : ∃ n : ℕ, ∃ ε ε₁ : ℝ, ε ≤ 1 ∧ Cascade b γ κ U c₀ ε ε₀ ε₁ n n₁ ∧
    Start κ U M a ε₁ n₁ n₂ ∧ Decays b γ ν₀ κ (amount c₀) 12 (128*U) a ε V n

theorem parameters (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (hU : 1 ≤ U) (hc : 0 < c₀) :
    ∃ n₁ n₂ : ℕ, ∃ ε₀ > (0:ℝ), ∀ N : ℝ, ∃ M : ℝ,
      ∀ ⦃R : ℝ⦄, 0 < R → ∃ a V : ℝ, Regime b γ ν₀ κ U c₀ N M R a ε₀ V n₁ n₂ := by
  have hκ : κ ∈ Ioo (0:ℝ) 3 := ⟨by linarith,by linarith only [hγ.1,hb.exponent.1,he]⟩
  obtain ⟨n,ε,hε,hcool⟩ := smooth hγ hb (by linarith only [he] : γ + κ = -ν₀)
    hκ (amount_pos hc) (by norm_num : (0:ℝ) < 12) (by linarith : 1 ≤ 128*U)
  obtain ⟨n₁,ε₀,hε₀,ε₁,hε₁,hcarry⟩ :=
    thresholds hγ hb he hk hU hc (lt_min hε zero_lt_one) n
  obtain ⟨n₂,hn₂,hs⟩ := starting hκ hU hε₁ n₁
  refine ⟨n₁,n₂,ε₀,hε₀,?_⟩
  intro N
  obtain ⟨K,hK,hk'⟩ := SpatialMoment.from_growth hγ n₂ hU N
  let M := N+K+1
  refine ⟨M,?_⟩
  intro R hR
  obtain ⟨a,ha,hR',hsp⟩ := hs M hR
  obtain ⟨V,hV,hv⟩ := hcool ha.1
  refine ⟨a,V,hU,by unfold M; linarith,hc,ha,hR',hV,hn₂,?_,_,_,_,min_le_right _ _,
    hcarry,hsp,hv le_rfl (min_le_left _ _)⟩
  intro T c C a A L q hq hN t ht hG
  have h₂ := (Uniform.moment_le hq.initial (by omega : 0 < 2*(n₂+6))
    (by omega : 2 ≤ 2*(n₂+6))).trans hN
  have h₃ := hk' hb.folded ⟨le_rfl,hγ.2⟩ hq h₂ t ht hG
  unfold M
  linarith only [hN,h₃]

end FarDecay
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
