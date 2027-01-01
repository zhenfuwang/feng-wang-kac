import FengWangKac.BoltzmannLogMorreySetting

/-! # Closing the pressure and weighted mass estimates on every classical interval -/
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

theorem Setting.bootstrap (h : Setting b γ κ τ I B N M R a δ ε ε₀ w n n₁ n₂)
    (hl : S.Limit φ u) (hb : b.Folded) (hk : κ ∈ Ioo (0:ℝ) 3)
    (hq : LogSolution b γ q₀ T c C a₁ A L) (he : q₀ 0 = f)
    (hp : AllCuts f κ I) (hi : ∀ r ∈ Ioc (0:ℝ) R, Light f r κ ε₀ n₁)
    (hm : moment (2*(n₂+6)) f ≤ N) (hv : velocityEntropy f (thermal τ w) ≤ δ^2/2) :
    ∀ t ∈ Icc (0:ℝ) T, StateAt (u t) (thermal τ w) κ a B δ ε n ∧
      moment (2*(n₂+6)) (q₀ t) ≤ M := by
  obtain ⟨_,hf,_,_,hc,hs⟩ := h.mechanism
  have hclose (t) (ht : t ∈ Icc (0:ℝ) T) : velocityL1 (u t) (thermal τ w) ≤ δ :=
    CapMass.MorreyData.stays_close hl hb hq he h.temperature h.tolerance hv ht
  have h₁ (z : ℝ) (hz : z ≤ T) (hP : ∀ t ∈ Icc (0:ℝ) z, AllCuts (u t) κ B) :
      ∀ t ∈ Icc (0:ℝ) z, StateAt (u t) (thermal τ w) κ a B δ ε n ∧
        moment (2*(n₂+6)) (q₀ t) ≤ M := by
    have hsub : Icc (0:ℝ) z ⊆ Icc 0 T := Icc_subset_Icc_right hz
    have hsp (t) (ht : t ∈ Icc (0:ℝ) z) := hs hl hq he hm (hsub ht)
      (fun s h' => hP s ⟨h'.1,h'.2.trans ht.2⟩) ((hclose t (hsub ht)).trans h.outer)
    have hL := hc hl h.size hP
      (fun t ht => hf (hl.density t ht.1) (hclose t (hsub ht)))
      (fun _ hr => hi _ ⟨hr.1,hr.2.trans h.available⟩) (fun t ht => (hsp t ht).1)
    exact fun t ht => ⟨⟨hP t ht,hclose t (hsub ht),hL t ht⟩,(hsp t ht).2⟩
  refine h₁ T le_rfl (advance hl hk.1 hk.2 hq he
    (fun _ hr x => (hp _ hr x).trans (by linarith only [h.margin])) ?_)
  intro t ht hP
  exact (h.gain hl ht.1 hp (fun s hs' => (h₁ t ht.2 hP s hs').1)).1

end LogMorrey
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
