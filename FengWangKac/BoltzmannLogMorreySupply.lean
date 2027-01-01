import FengWangKac.BoltzmannLogMorreyChoose
import FengWangKac.BoltzmannMorreyDataTransfer

/-! # Obtaining the starting cap from a single initial moment and a pressure bound -/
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
namespace LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}

def Supplies (b : Angular) (γ κ τ B N M a ε : ℝ) (w : Velocity) (n n₁ : ℕ) : Prop :=
  ∀ ⦃f : Velocity → ℝ⦄ ⦃S : Scheme b γ f⦄ ⦃φ : ℕ → ℕ⦄ ⦃u q : ℝ → Velocity → ℝ⦄
    ⦃T c C a' A L t : ℝ⦄, S.Limit φ u → LogSolution b γ q T c C a' A L → q 0 = f →
    moment (2*(n₁+6)) f ≤ N → t ∈ Icc (0:ℝ) T →
    (∀ z ∈ Icc (0:ℝ) t, AllCuts (u z) κ B) →
    velocityL1 (u t) (thermal τ w) ≤ a^(3:ℝ) →
    Light (u t) a κ ε n ∧ moment (2*(n₁+6)) (q t) ≤ M

theorem supply (hγ : VerySoft γ) (hb : b.Folded) (hk : κ ∈ Ico (2:ℝ) 3)
    (hB : 1 ≤ B) (hε : 0 < ε) (n : ℕ) :
    ∃ n₁ : ℕ, ∀ ⦃τ : ℝ⦄, 0 < τ → ∀ N : ℝ, ∃ M : ℝ,
      ∀ ⦃R : ℝ⦄, 0 < R → ∃ a ∈ Ioc (0:ℝ) (1/5), a ≤ R ∧
        ∀ w : Velocity, Supplies b γ κ τ B N M a ε w n n₁ := by
  have hκ : 0 < κ := by linarith only [hk.1]
  obtain ⟨k,hk₀,hchoose⟩ := CapMass.MorreyData.choose_order hκ hk.2 n
  let m := k+n
  have hm : 0 < m := by unfold m; omega
  refine ⟨m,?_⟩
  intro τ hτ N
  obtain ⟨K,_,hK⟩ := SpatialMoment.from_growth hγ m hB N
  refine ⟨N+K,?_⟩
  intro R hR
  have h₁ := CapMass.MorreyData.base_one hτ
  obtain ⟨a,⟨ha,ha'⟩,ha₁⟩ := (((eventually_mem_set.mpr (Ioc_mem_nhdsGT
    (by norm_num : (0:ℝ) < 1/5))).and (eventually_mem_set.mpr (Ioc_mem_nhdsGT hR))).and
      (hchoose (M := N+K) h₁ hε)).exists
  refine ⟨a,ha,ha'.2,?_⟩
  intro w f S φ u q T c C a' A L t hl hq hi hN ht hp hv
  have h₀ : moment (2*(m+6)) (q 0) ≤ N := by rwa [hi]
  have h₂ := (Uniform.moment_le hq.initial (by omega : 0 < 2*(m+6))
    (by omega : 2 ≤ 2*(m+6))).trans h₀
  have h₃ : moment (2*(m+6)) (q t) ≤ N+K := by
    refine (hK hb ⟨le_rfl,hγ.2⟩ hq h₂ t ht ?_).trans (add_le_add h₀ le_rfl)
    intro z hz
    exact CapMass.MorreyData.growth_congr
      ((hp z ⟨hz.1.le,hz.2.le⟩).quadratic (hl.density z hz.1.le) hk.1 hB)
      (hl.agreement hq hi ⟨hz.1.le,hz.2.le.trans ht.2⟩)
  have h₄ := (Uniform.moment_le (hq.slice t ht) (by omega : 0 < 2*(m+6))
    (by omega : m ≤ 2*(m+6))).trans h₃
  have hh := BalanceTail.ThermalTail.weighted (hq.slice t ht) (hl.agreement hq hi ht) h₄ hm
  have hd := hl.density t ht.1
  exact ⟨(ha₁ hd (CapMass.MorreyData.outer_growth hd hτ ha.1 hv) hh).mass,h₃⟩

end LogMorrey
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
