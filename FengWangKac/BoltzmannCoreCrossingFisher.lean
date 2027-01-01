import FengWangKac.BoltzmannMassCrossingFisher
import FengWangKac.BoltzmannSpatialFloorCreation

/-! # Uniform weighted Fisher creation using only a compact positive core -/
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
namespace CoreCrossing
open MassCrossing
open KineticBand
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
variable {w₀ : Tuning κ ν₀}
open SharpCooling Partial CriticalStability
variable {j₀ : ℕ} {k₀ : ℝ}
variable {κ₀ κ₁ κ₂ κ₃ γ₂ γ₃ U₃ N₄ d₆ M₂ J₂ η₁ : ℝ} {w₁ : Tuning κ₀ ν₀}
variable {a₄ V₂ U₄ s₂ R₁ Y₃ N₅ κ₄ : ℝ} {n₆ n₇ : ℕ}
open Appendix.Regularized
variable {c₃ A₃ : ℝ}

theorem creation (h₀ : VerySoft γ₀) (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1)
    (hc : 0 < c₀) (hU : 1 ≤ U) (j₀ : ℕ) :
    ∃ n : ℕ, ∀ T ∈ Ioc (0:ℝ) 1, ∀ N₀ : ℝ, ∃ I > (0:ℝ),
      ∀ ⦃γ Λ c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
        γ ∈ Icc γ₀ (-2) → Fisher.SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
        LogSolution b γ u T c C a A L →
        (∀ t ∈ Icc 0 T, ∀ v, ‖v‖ ≤ 10 → c₀/4 ≤ u t v) →
        (∀ t ∈ Icc 0 T, CapMass.Growth (u t) 0 U 2) →
        moment (2*(n+6)) (u 0) ≤ N₀ →
        Fisher.PowerWeight.info j₀ (u T) ≤ I ∧ moment (2*(j₀+6)) (u T) ≤ I := by
  obtain ⟨i,hi,hw⟩ := FisherCreation.weighted h₀ hb hν j₀
  let n := max i j₀
  refine ⟨n,?_⟩
  intro T hT N₀
  obtain ⟨K,hK,hk⟩ := SpatialMoment.from_growth h₀ n hU N₀
  have hx : 0 < |N₀|+K := by positivity
  obtain ⟨c₁,hc₁,A₁,hA₁,hgain⟩ := SpatialFloor.create hb hU hT
    (show min (c₀/4) 1 ∈ Ioc (0:ℝ) 1 from ⟨lt_min (by positivity) one_pos,min_le_right _ _⟩)
  obtain ⟨P,hP,hp⟩ := hw c₁ A₁ _ hc₁ hA₁ hx (T-T/16) (by linarith [hT.1])
  refine ⟨max P (|N₀|+K),hP.trans_le (le_max_left _ _),?_⟩
  intro γ Λ c C a A L u hγ hg hs hu hl hcuts hn
  have h₂ := (Uniform.moment_le hu.initial (by omega : 0 < 2*(n+6))
    (by omega : 2 ≤ 2*(n+6))).trans hn
  have hm (r) (hr : r ∈ Icc 0 T) {p : ℕ} (h : p ≤ 2*(n+6)) : moment p (u r) ≤ |N₀|+K :=
    (Uniform.moment_le (hu.slice _ hr) (by omega : 0 < 2*(n+6)) h).trans
      ((hk hb.folded hγ hu h₂ r hr (fun s he => hcuts s ⟨he.1.le,he.2.le.trans hr.2⟩)).trans
        (add_le_add (hn.trans (le_abs_self _)) le_rfl))
  have hsoft : VerySoft γ := ⟨h₀.1.trans_le hγ.1,hγ.2⟩
  have ha := hgain hsoft hu hcuts (fun t ht v hv =>
    (min_le_left _ _).trans (hl t ht v (by linarith)))
  have ht : T/16 ∈ Icc (0:ℝ) T := ⟨by linarith [hT.1],by linarith [hT.1]⟩
  have hlate := shifted_log hu ht
  have hi' := hp hγ hg hs hlate ((sub_le_self _ ht.1).trans hT.2)
    (fun _ hr => ha _ (add_time hr)) (fun _ hr =>
      hm _ (Icc_subset_Icc ht.1 le_rfl (add_time hr)) (by unfold n; omega)) le_rfl
  rw [translateTime,add_sub_cancel] at hi'
  exact ⟨hi'.trans (le_max_left _ _),(hm T (right_mem_Icc.mpr hu.time)
    (by unfold n; omega)).trans (le_max_right _ _)⟩

end CoreCrossing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
