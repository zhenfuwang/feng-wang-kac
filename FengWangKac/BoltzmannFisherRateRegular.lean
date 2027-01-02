import FengWangKac.BoltzmannFisherRatePressure
import FengWangKac.BoltzmannRibbonPatchRegular

/-! # Local regularity from positive time occupancy of thin plates and mass growth -/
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
variable {j q θ₀ c₀ C₀ η₀ r₀ δ₀ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ Y₀ H₁ H₂ H₃ δ₁ : ℝ}
namespace FisherRate
open LocalMass.Interior CriticalBand Sharp.Rosenthal
open LocalFisher LossWindow CapMass
open Appendix.Regularized

theorem Frequency.vanishing (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hk : 2 ≤ κ) (he : κ = -(γ+ν₀))
    (hs : 0 ≤ s) (hτ : s < τ) (hK : 1 ≤ K)
    (hm : ∀ t ∈ Icc s T, Mass (u t) κ K) (hw : Frequency u s T κ ν₀)
    (hY : 0 ≤ Y) (hε : 0 < ε) :
    ∃ a > (0:ℝ), ∀ t ∈ Icc τ T, ∀ r ∈ Ioc (0:ℝ) a, ∀ y, ‖y‖ ≤ Y →
      sample (CapMass.cap r) (u t) y ≤ ε*r^κ := by
  obtain ⟨B,hB,a,ha,h⟩ := hw.high hl hb hk he hs hτ hK hm hε
  obtain ⟨a',ha',h'⟩ := CriticalBand.interior hl hb hk he hs hτ hm hK hB hY hε
  refine ⟨min a a',lt_min ha ha',?_⟩
  intro t ht r hr y hy
  by_contra! hz
  exact hz.not_ge (h' t ht r ⟨hr.1,hr.2.trans (min_le_right _ _)⟩ y hy
    (h t ht r ⟨hr.1,hr.2.trans (min_le_left _ _)⟩ y hz))

open Partial Relaxation

theorem Frequency.regular (hw : Frequency u s T (-γ-ν₀) ν₀) (hl : S.Limit φ u)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hc : γ+ν₀ < -2)
    (hs : 0 ≤ s) (ht : s < T) (hK : 1 ≤ K)
    (hm : ∀ t ∈ Icc s T, Mass (u t) (-γ-ν₀) K) : LocallyBounded u T := by
  have hk : 2 ≤ -γ-ν₀ := by linarith
  have ht' := hs.trans_lt ht
  obtain ⟨τ,hτ,ht₀⟩ := exists_between ht
  have h₁ : ∀ᶠ r in 𝓝[>] (0:ℝ), Icc (T-1*r^ν₀) T ⊆ Icc τ T := by
    filter_upwards [small_cost hb.exponent.1 (sub_pos.mpr ht₀) 1] with r hr
    exact Icc_subset_Icc_left (by linarith)
  have h₂ : FreeCone.Caps u T 1 ν₀ (-γ-ν₀) K := by
    filter_upwards [h₁,self_mem_nhdsWithin] with r hr hr'
    intro t htt
    exact CapMass.peak_le fun x => (hm t (Icc_subset_Icc_left hτ.le (hr htt))).cap
      (mem_Ioi.mp hr') x
  refine AngularWindow.regular hl hb hc ht' one_pos h₂ ?_
  intro Y hY ε hε
  obtain ⟨a,ha,h⟩ := Frequency.vanishing hl hb hk (by ring) hs hτ hK hm hw hY.le hε
  filter_upwards [h₁,Ioc_mem_nhdsGT ha] with r hr hr'
  intro t htt y hy
  exact h t (hr htt) r hr' y ((norm_le_bracket y).trans hy)

theorem Control.regular (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hs : 0 ≤ s) (ht : s < T) (hq : 1 < q)
    (hα : (-γ-ν₀-α)*q+ν₀ < 2*q)
    (h : Control u s T (-γ-ν₀) ν₀ q α X) : LocallyBounded u T := by
  have hk : -γ-ν₀ < 3 := by linarith [S.soft.1,hb.exponent.1]
  obtain ⟨τ,hτ,hτ'⟩ := exists_between ht
  obtain ⟨K,hm⟩ := (h.exclusion hl hs hk hq).mass hl hb (by ring) (by linarith) hs hτ
  have hs' := hs.trans hτ.le
  have hw := (h.shrink hτ.le).often hl hs' hk hm hα
  exact hw.frequency.regular hl hb hc hs' hτ' (hm _ (left_mem_Icc.mpr hτ'.le)).bound hm

end FisherRate
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
