import FengWangKac.BoltzmannDiffuseCrossingEntry
import FengWangKac.BoltzmannDiffuseCrossingLifespan
import FengWangKac.BoltzmannMassCrossingConclusion

/-! # A common strictly supercritical strip for critical masses under an entropy bound -/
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
namespace Diffuse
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

theorem crossing (h₀ : VerySoft γ₀) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hκ₀ : 2 < -(γ₀+ν₀)) (hU : 2 ≤ U) (H J : ℝ)
    (hτ : 0 < τ) (w : Velocity) :
    ∃ n₁ k : ℕ, ∃ ε₀ > (0:ℝ), ∀ N₀ : ℝ, ∀ a ∈ Ioc (0:ℝ) (1/5),
    ∃ m : ℕ, ∀ N₁ : ℝ, ∃ d > (0:ℝ), ∃ B ≥ (1:ℝ), ∃ V ≥ (1:ℝ),
      ∀ ⦃γ κ Λ C a₁ L : ℝ⦄ ⦃f : Velocity → ℝ⦄ (hf : Datum f C a₁ L) (hγ : VerySoft γ),
        κ = -(γ+ν₀) → 2 < κ → κ ≤ 2+d → ISV.Criterion (unfolded b) γ ν₀ Λ →
        SameMoments f (thermal τ w) → Data f U H J a ε₀ κ n₁ →
        moment (2*(k+6)) f ≤ N₀ → moment (2*(m+6)) f ≤ N₁ →
        Outcome b γ ν₀ κ C a₁ L B V f hf hb.folded hγ := by
  have hν : ν₀ < 1 := by linarith only [h₀.1,hκ₀]
  have hU' : 1 ≤ U := by linarith
  obtain ⟨n,ε,hε,hh⟩ := lifespan h₀ hb hκ₀.le hU H J
  obtain ⟨i,hi⟩ := entry h₀ hb hν hU' hτ w
  refine ⟨n,max n i,ε,hε,fun N₀ a ha => ?_⟩
  obtain ⟨M,_,hM⟩ := hh N₀
  obtain ⟨V,hV,T,hT,hs⟩ := hM ha
  have hp : 0 < SharpCooling.upper ν₀ 2 V (T/4) :=
    (zero_lt_one.trans_le hV).trans_le (le_max_left _ _)
  obtain ⟨m,hm⟩ := hi T hT N₀ _ hp
  refine ⟨m,fun N₁ => ?_⟩
  obtain ⟨d,hd,Z,hZ,hend⟩ := hm N₁
  refine ⟨min d (-(γ₀+ν₀)-2),lt_min hd (sub_pos.mpr hκ₀),128*max U (π*4/3*Z),
    one_le_mul_of_one_le_of_one_le (by norm_num) (hU'.trans (le_max_left _ _)),
    max V Z,hV.trans (le_max_left _ _),?_⟩
  intro γ κ Λ C a₁ L f hf hγ he hk hδ hg heq hinput hN₀ hN₁
  have hγ' : γ₀ ≤ γ := by linarith only [he,hδ,min_le_right d (-(γ₀+ν₀)-2)]
  have hκ : κ ∈ Ico (2:ℝ) 3 := ⟨hk.le,by linarith only [he,hγ.1,hb.exponent.1]⟩
  obtain ⟨q,c,C',a',A',L',hq₀,hq,hcuts,hcool⟩ :=
    hs hf hγ hγ' he hk.le hg.gap hg.square hinput
      (BalanceTail.Cooling.moment_below hf.slice hN₀ (le_max_left _ _))
  refine MassCrossing.restart hf hb hγ hg.gap hg.square hq hq₀ hκ hU' hZ (fun _ ht =>
    (hcuts _ ht).1) hcool ?_
  have ht₀ : 0 < T/4 := by linarith only [hT.1]
  have hm' (s) (ht : s ∈ Icc (T/4) T) (v) : q s v ≤ SharpCooling.upper ν₀ 2 V (T/4) :=
    (hcool s ⟨ht₀.trans_le ht.1,ht.2⟩ v).trans
      ((SharpCooling.upper_anti hb.exponent.1 hκ.2 ht₀ ht.1).trans
        (MassCrossing.envelope ht₀ hb.exponent.1 hκ hV))
  refine hend ⟨hγ',hγ.2⟩ hg.gap hg.square hq hm'
    (fun _ ht => weaken (hcuts _ ht).1 hU' hk.le) ?_ (by rwa [hq₀]) (by rwa [hq₀])
    (hm' T (right_mem_Icc.mpr (by linarith only [hT.1]))) (by linarith only [hk,he])
    (by linarith only [he,hδ,min_le_left d (-(γ₀+ν₀)-2)])
  rw [hq₀]
  exact BalanceTail.Cooling.moment_below hf.slice hN₀ (le_max_right _ _)

end Diffuse
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
