import FengWangKac.BoltzmannTransverseDecayScale
import FengWangKac.BoltzmannTransverseDecayAggregate

/-! # Coercivity from coarse ball growth and bulk mass alone -/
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
namespace TransverseDecay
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
open RibbonPatch (plate packet_bound)
open CriticalBand (packet sample_packet)

def Supply (R B κ M δ : ℝ) : Prop :=
  ∀ ⦃f : Velocity → ℝ⦄ ⦃ρ : ℝ⦄, Density f → Transverse.Bulk f R → ρ ≤ δ →
    (∀ t > (0:ℝ), ρ ≤ t → ∀ y, (∫ w in closedBall y t, f w) ≤ 128*B*t^κ) →
    ∀ x, ∃ g, Transverse.Partners f g x (1+‖x‖) M (128*B) κ ρ

theorem price (hg : Charges b ν₀ G₀) (M Q : ℝ) :
    ∃ G : ℝ, Charges b ν₀ G ∧ M^ν₀*Q ≤ G*blurCharge := by
  let G := max G₀ (M^ν₀*Q/blurCharge)
  have he : G₀ ≤ G := le_max_left _ _
  refine ⟨G,⟨hg.folded,hg.size.trans he,fun e => (hg.linear e).trans he,fun e R hr =>
    (hg.minimum e R hr).trans (mul_le_mul_of_nonneg_right he (by positivity)),
    fun e => (hg.cubic e).mono fun _ h => h.trans he⟩,?_⟩
  exact (div_le_iff₀ blur_pos).mp (le_max_right _ _)

theorem coercive (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hν : ν₀ < 1) (he : -(γ+ν₀) ≤ κ)
    (hs : Supply R B κ M δ) (hu : Transverse.Bulk f R)
    (hkm : M^2 ≤ K) (hδ : L*r ≤ min δ (1/(2*M)))
    (hcost : M^ν₀ * Transverse.toll D M (128*B) κ n l ν₀ ≤ G*blurCharge) :
    Coercive b γ ν₀ G (Diffuse.fraction (1/4) l) ((M^3)⁻¹) f K L r κ B n := by
  intro ψ Z X α J Z₁ C E U x hγ hf hp hZ hZ' hX hk ha hi hC hu' hK hJ hz hz'
    hlr hlz hψ hw' hw hB hP hJL hint
  subst ψ
  obtain ⟨g,hg'⟩ := hs hf hu (le_min_iff.mp hδ).1 (fun a h h' y => hP.ball hf hB hk y a h h') x
  rw [← hX] at hg'
  have h₀ := aggregate hb hg hν hγ hf hp hZ hZ' hX hg' hkm (le_min_iff.mp hδ).2 he hk ha hi
    hC hu' hK hJ hz hz' hlr hlz hw hw' hB hP hJL hint
  have hE := (hi J ⟨le_rfl,hz⟩).prox
  have h₁ := transfer hg'.radius hK hp.radius hg'.size hb.lower_pos hb.exponent.1 hE hZ' hg.size hcost
  rw [← le_sub_iff_add_le,add_sub_assoc]
  exact h₀.trans (add_le_add le_rfl h₁)

end TransverseDecay
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
