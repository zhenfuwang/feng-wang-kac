import FengWangKac.BoltzmannRightPowerLogPower

/-! # At singular times the punctured integral grows at least as a positive power -/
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
namespace RightPower
open RightEnd
variable {b₁ b₂ R₁ R₂ K₂ : ℝ}
open LocalMass.Interior CriticalBand Sharp.Rosenthal CapMass Partial
open MassTime (radius_pos radius_one twice)
variable {Z₁ : ℝ → ℝ} {k : ℕ} {A₂ A₃ K₁ α₁ V₀ : ℝ}

open CriticalBand.Single

/-- All constants precede the singular time and the mass majorant in
the quantifiers. No smoothness to the right is assumed. -/
theorem necessary (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (hq : q ∈ Ioc (0:ℝ) 1) :
    ∃ p > (0:ℝ), ∀ τ > (0:ℝ), ∃ d ∈ Ioc (0:ℝ) τ, ∃ c > (0:ℝ),
    ∀ s > (0:ℝ), ¬ LocallyBounded u s → ∀ᶠ n : ℕ in atTop,
      ∀ Z : ℝ → ℝ, (∀ t, 0 ≤ Z t) → IntegrableOn Z (Ioc s (s+d)) →
        Mass u s d (κ+ν₀-ν₀*q) Z → c*(n:ℝ)^p < integral s d q n Z := by
  have hν : ν₀ < 1 := by linarith [S.soft.1]
  have hv : ν₀ ∈ Ioo (0:ℝ) 1 := ⟨hb.exponent.1,hν⟩
  obtain ⟨p⟩ := plan (show κ ∈ Ico (2:ℝ) 3 from
    ⟨hk,by linarith [S.soft.1,hb.exponent.1]⟩) hv
  obtain ⟨G,hG⟩ := charges hb hν
  have hcost := RightEnd.cost_nn (ν₀ := ν₀) S.soft (zero_le_one.trans hG.size)
  have ha := logPower_pos p
  refine ⟨logPower p*q,mul_pos ha hq.1,fun τ hτ => ?_⟩
  let d := min τ (1/(1+2*RightEnd.cost γ ν₀ G))
  have hd : 0 < d := lt_min hτ (by positivity)
  have hc₀ := (le_div_iff₀ (by positivity : 0 < 1+2*RightEnd.cost γ ν₀ G)).mp
      (show d ≤ 1/(1+2*RightEnd.cost γ ν₀ G) from min_le_right _ _)
  have hc : 2*RightEnd.cost γ ν₀ G*d ≤ 1 := by linarith only [hc₀,hd]
  have hd' : d ∈ Ioc (0:ℝ) 1 := ⟨hd,by nlinarith only [hc₀,mul_nonneg hd.le hcost]⟩
  have hp := RightEnd.price_pos hv.1 hd κ
  obtain ⟨c,hc',hsmall⟩ := log_equiv ha hq.1 hp
  refine ⟨d,⟨hd,min_le_left _ _⟩,c,hc',?_⟩
  intro s hs hbad
  have ht : Tendsto MassTime.radius atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨MassTime.radius_limit,Eventually.of_forall radius_pos⟩
  filter_upwards [log_size,cutoff_large hv hd (logPower p),hsmall,
    ht.eventually (Single.obstruction p hl hb he hk hs hbad)] with n hn hcut hlg ho
  intro Z hz hi hm
  let M := (-Real.log (MassTime.radius n))^logPower p
  have hM : 0 < M := Real.rpow_pos_of_pos hn.1 _
  have hw := hm.schedule n hv.1 hd' hq.1 hM ⟨radius_pos n,hcut⟩ hz hi
  by_contra! h
  obtain ⟨x,hx⟩ := ho
  apply hx.not_ge
  refine pressure hl hb hν he (by linarith) hG hs.le hd hc hq hM.le hw ?_ x
  rw [expense]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left h hp.le)).trans hlg

end RightPower
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
